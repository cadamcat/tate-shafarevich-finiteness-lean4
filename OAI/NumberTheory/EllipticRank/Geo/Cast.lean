-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Geo.Farm
public import OAI.NumberTheory.EllipticRank.Geo.Score

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

open Rise
namespace Step
variable (f : Step p)

abbrev Columns := Fin f.r.C
abbrev Rows := Fin f.r.R

/-- Panel copy index within batch: strand (bypass, phase) and z tile. -/
abbrev Patch := f.Strand × RID p

def tile (j : f.Patch) := f.r.assign j.1.1 j.2

variable (σ : Design p) (l : Layer p)

def sw := f.s.total l * f.r.side

def baseX (j : f.Patch) (i) :=
  f.s.level l + f.s.total l * f.r.cx σ j.1.1 j.2 i

def baseZ (j : f.Patch) (i) :=
  f.t.level l + f.s.total l * f.r.cz σ j.2 i

def normX (x : Point p.e.d) (i) := (x i - f.s.level l) / f.s.total l
def normY (y : Point p.e.d) (i) := (f.hop l - y i) / f.s.total l
def normZ (z : Point p.e.d) (i) := (z i - f.t.level l) / f.s.total l

/-- Relation in normalized coordinates for exact ballast sum. -/
theorem norm_sum (x y) : f.normX l x = f.normY l y + f.normZ l (x+y) := by
  funext i
  simp only [normX,normY,normZ,Pi.add_apply,f.level_hop]
  ring

theorem span_eq : f.spark l = f.r.t * f.sw l := by rw [spark,sw,Rise.span]; ring

theorem row_eq : (1+f.r.t)*f.sw l = f.s.total l * f.r.row := by
  rw [f.r.row_split,sw,Rise.span]
  ring

theorem base_eq (j) : f.baseZ σ l j = f.baseX σ l j + f.sparkCenter l (f.tile j) := by
  funext i
  simp only [baseZ,baseX,f.level_hop,Pi.add_apply,sparkCenter,tile,f.r.cx_eq]
  ring

variable (b : Batch p)

def tilesX (i : f.Columns) (j : f.Patch) :=
  f.farm b f.s i.val j.1 1 (Inside f.r.side (f.r.cx σ j.1.1 j.2))

def tilesY (r : f.Rows) (i : f.Columns) (u : f.r.YID) :=
  Set.range (fun d => f.fuel b ((r,i),u,d))

def tilesZ (r : f.Rows) (j : f.Patch) :=
  f.farm b f.t r.val j.1 f.r.h (Inside f.r.row (f.r.cz σ j.2))

/-- Activation panel; compare `beam` (`valid` in Geo/Parade). -/
abbrev lamp : Panel p.e p.stock where
  I := f.Columns
  R := f.Rows
  J := f.Patch
  T := f.r.YID
  tile := f.tile
  X := f.tilesX σ b
  Y := f.tilesY b
  Z := f.tilesZ σ b
  z := f.s.level b.1.1
  t := f.r.t
  tag := f.s.paint
  shift := f.i.stripe
  active := f.i.tag
  w := fun _ => f.sw b.1.1
  c := f.baseX σ b.1.1
  b := f.sparkCenter b.1.1
  fx := fun j x => - f.r.xScore σ j.1.1 j.2 (f.normX b.1.1 x)
  fy := fun u y => f.r.yScore u (f.normY b.1.1 y)
  fz := fun j z => - f.r.zScore σ j.1.1 j.2 (f.normZ b.1.1 z)

/- normalized cores -/
private theorem div_center {q c w a t : ℝ} (p : 0 < w)
    (h : |q - (c+w*a)| ≤ w*t/2) : |(q-c)/w-a| ≤ t/2 := by
  apply le_of_mul_le_mul_left _ p
  rw [← abs_of_pos p,← abs_mul,abs_of_pos p,mul_sub,mul_div_cancel₀ _ p.ne',sub_sub,
    ←mul_div_assoc]
  exact h

theorem core_x {j : f.Patch} {x}
    (h : (((f.lamp σ b).rx j).core p.e.margin).Mem x) :
    Inside ((1-p.e.margin)*f.r.side) (f.r.cx σ j.1.1 j.2) (f.normX b.1.1 x) := by
  intro i
  apply div_center (by (set_option backward.isDefEq.respectTransparency false in
                        let q2 := f.s.toShape
                        let q3 := b.1.fst
                        let q4 := Shape.total q2 q3
                        let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                        have q6 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                        let q7 := (Stage.e p).zmin
                        have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 50 50 q6) rfl
                        have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 25 25 q6) rfl
                        have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 24 1 q6) rfl
                        have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 12 12 q6) rfl
                        have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 6 6 q6) rfl
                        have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 3 3 q6) rfl
                        have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 1 q6) rfl
                        have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q6) rfl
                        let q24 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps)
                        have q25 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q24
                        let q26 := (Stage.e p).s
                        have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 2 1 q6) rfl
                        have q28 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _))
                          (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 q6) rfl)) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q26) q27
                        have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 3 3 q6) rfl
                        have q30 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q28 q29
                        have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 6 6 q6) rfl
                        have q32 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q30 q31
                        have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 12 12 q6) rfl
                        have q34 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q32 q33
                        have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 24 24 q6) rfl
                        have q36 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q34 q35
                        have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 48 48 q6) rfl
                        have q38 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q36 q37
                        have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 96 1 q6) rfl
                        have q40 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q38 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q26) q39
                        have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 97 97 q6) rfl
                        have q42 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q40 q41
                        have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 194 1 q6) rfl
                        have q44 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q42 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q26) q43
                        have q45 := RankCircuits.Cash.Proof.preB q26 _ _ _ 195 195 q6
                        have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
                        have q47 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q44 q46
                        have q48 := RankCircuits.Cash.Proof.preB q26 _ _ _ 390 390 q6
                        have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                        have q50 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q47 q49
                        have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 780 1 q6) rfl
                        have q52 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q50 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q26) q51
                        have q53 := RankCircuits.Cash.Proof.preB q26 _ _ _ 781 781 q6
                        have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
                        have q55 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q52 q54
                        have q56 := RankCircuits.Cash.Proof.preB q26 _ _ _ 1562 1562 q6
                        have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
                        have q58 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q55 q57
                        have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 3124 1 q6) rfl
                        have q60 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q58 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q26) q59
                        have q61 := RankCircuits.Cash.Proof.preB q26 _ _ _ 3125 3125 q6
                        have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
                        have q63 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q60 q62
                        have q64 := RankCircuits.Cash.Proof.preB q26 _ _ _ 6250 6250 q6
                        have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
                        have q66 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q63 q65
                        have q67 := RankCircuits.Cash.Proof.preB q26 _ _ _ 12500 12500 q6
                        have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
                        have q69 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q66 q68
                        have q70 := RankCircuits.Cash.Proof.preB q26 _ _ _ 25000 25000 q6
                        have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
                        have q72 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q69 q71
                        have q73 := RankCircuits.Cash.Proof.preB q26 _ _ _ 50000 50000 q6
                        have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
                        have q75 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q72 q74
                        let q76 := q26 ^ 100000
                        let q77 := q76⁻¹
                        have q78 := RankCircuits.Cash.Proof.invOther _ _ _ _ q75 q75 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q77)
                        have q79 := RankCircuits.Cash.L.linkGiven _ _ _ q78 (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                        let q81 := RankCircuits.Cash.Proof.pre q77 1 RankCircuits.Cash.Proof.eps
                        have q82 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q76)
                        let q88 := RankCircuits.Cash.Proof.pre q26 100000 RankCircuits.Cash.Proof.eps
                        have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q90 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q88)
                        have q91 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q75 q89) q90
                        have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 1 1 q6) rfl
                        have q115 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q26 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q26)
                          (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (Stage.s_rule p))
                        have q117 := fun (q113 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q114 1 1 _
                          (RankCircuits.Cash.L.packD _ _ q115) (RankCircuits.Cash.L.packD _ _ q115) q113 rfl
                        have q119 := fun (q112 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 3 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q27 _ 1 _
                          (RankCircuits.Cash.L.refute _ _ q117) (RankCircuits.Cash.L.packD _ _ q115) q112 rfl
                        have q121 := fun (q111 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 6 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q29 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q119) (RankCircuits.Cash.L.refute _ _ q119) q111 rfl
                        have q123 := fun (q110 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 12 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q31 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q121) (RankCircuits.Cash.L.refute _ _ q121) q110 rfl
                        have q125 := fun (q109 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 24 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q33 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q123) (RankCircuits.Cash.L.refute _ _ q123) q109 rfl
                        have q127 := fun (q108 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 48 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q35 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q125) (RankCircuits.Cash.L.refute _ _ q125) q108 rfl
                        have q129 := fun (q107 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 96 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q37 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q127) (RankCircuits.Cash.L.refute _ _ q127) q107 rfl
                        have q131 := fun (q106 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 97 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q39 _ 1 _
                          (RankCircuits.Cash.L.refute _ _ q129) (RankCircuits.Cash.L.packD _ _ q115) q106 rfl
                        have q133 := fun (q105 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 194 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q41 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q131) (RankCircuits.Cash.L.refute _ _ q131) q105 rfl
                        have q135 := fun (q104 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 195 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q43 _ 1 _
                          (RankCircuits.Cash.L.refute _ _ q133) (RankCircuits.Cash.L.packD _ _ q115) q104 rfl
                        have q137 := fun (q103 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 390 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q46 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q135) (RankCircuits.Cash.L.refute _ _ q135) q103 rfl
                        have q139 := fun (q102 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 780 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q49 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q137) (RankCircuits.Cash.L.refute _ _ q137) q102 rfl
                        have q141 := fun (q101 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 781 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q51 _ 1 _
                          (RankCircuits.Cash.L.refute _ _ q139) (RankCircuits.Cash.L.packD _ _ q115) q101 rfl
                        have q143 := fun (q100 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 1562 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q54 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q141) (RankCircuits.Cash.L.refute _ _ q141) q100 rfl
                        have q145 := fun (q99 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 3124 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q57 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q143) (RankCircuits.Cash.L.refute _ _ q143) q99 rfl
                        have q147 := fun (q98 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 3125 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q59 _ 1 _
                          (RankCircuits.Cash.L.refute _ _ q145) (RankCircuits.Cash.L.packD _ _ q115) q98 rfl
                        have q149 := fun (q97 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 6250 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q62 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q147) (RankCircuits.Cash.L.refute _ _ q147) q97 rfl
                        have q151 := fun (q96 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 12500 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q65 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q149) (RankCircuits.Cash.L.refute _ _ q149) q96 rfl
                        have q153 := fun (q95 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 25000 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q68 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q151) (RankCircuits.Cash.L.refute _ _ q151) q95 rfl
                        have q155 := fun (q94 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 50000 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q71 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q153) (RankCircuits.Cash.L.refute _ _ q153) q94 rfl
                        have q157 := fun (q93 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q88) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q74 _ _ _ (RankCircuits.Cash.L.refute _ _ q155)
                          (RankCircuits.Cash.L.refute _ _ q155) q93 rfl
                        have q158 := RankCircuits.Cash.L.negD _ _ _ q89 (RankCircuits.Cash.L.refute _ _ q157)
                        have q160 := fun (q87 : q76 ≤ 0) => have q92 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q91 q87 :); have q159 := (RankCircuits.Cash.L.intersect _ 5 2
                          (RankCircuits.Cash.L.packD _ _ q92) q158 :); (RankCircuits.Cash.L.botD _ q159 :)
                        have q161 := fun (q80 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81) 6) => have q86 := (fun (q83 : 0 < q77) => have q84 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _
                          (@RankCircuits.Cash.Proof.normSub ℝ _ q77 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q77) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _)
                          (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q83 :); have q85 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q84) q80 :);
                          (RankCircuits.Cash.L.botD _ q85 :) :); (Or.elim (And.left (And.right q82)) q86 q160 :)
                        have q162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q81) (@Eq.refl Bool true)
                        have q163 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 q77 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81)
                          (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q77) q162
                        have q164 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 q76) q163
                        have q165 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q166 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q76) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q81) q164 q165
                        have q167 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q166 (@RankCircuits.Cash.Proof.aj ℝ _ q24 _)
                        have q168 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q167 (Stage.zmin_rule p)
                        have q169 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q170 := @RankCircuits.Cash.Proof.left1 ℝ _ q24 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q81) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81) RankCircuits.Cash.Proof.z q24 q169 (@RankCircuits.Cash.Proof.azr ℝ q5 q24)
                        let q171 := RankCircuits.Cash.Proof.pre (Real.log q76⁻¹) 1 RankCircuits.Cash.Proof.eps
                        have q172 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q171 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        let q173 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q24) 1 RankCircuits.Cash.Proof.eps
                        have q174 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q173)
                        have q175 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q172 q174
                        have q176 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q171 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q177 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q173 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q178 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                        have q179 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q171) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q173) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q171) (RankCircuits.Cash.Proof.leaf
                          ⟨1, 0, 0⟩ q173) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q176 q177 q178
                        have q180 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q171) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q173))
                        have q182 := fun (q23 : RankCircuits.Cash.L.D q24 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q25 q79 q170 q175 _ _ 5 7 q23 (RankCircuits.Cash.L.refute _ _ q161) (RankCircuits.Cash.L.packD _ _ q168)
                          (RankCircuits.Cash.L.negD _ _ _ q179 q180) (@Eq.refl Bool true)
                        have q184 := fun (q21 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q22 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q182) (RankCircuits.Cash.L.refute _ _ q182) q21 rfl
                        have q186 := fun (q19 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 3 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q184) (RankCircuits.Cash.L.refute _ _ q182) q19 rfl
                        have q188 := fun (q17 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 6 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q18 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q186) (RankCircuits.Cash.L.refute _ _ q186) q17 rfl
                        have q190 := fun (q15 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 12 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q16 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q188) (RankCircuits.Cash.L.refute _ _ q188) q15 rfl
                        have q192 := fun (q13 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 24 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q14 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q190) (RankCircuits.Cash.L.refute _ _ q190) q13 rfl
                        have q194 := fun (q11 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 25 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q12 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q192) (RankCircuits.Cash.L.refute _ _ q182) q11 rfl
                        have q196 := fun (q9 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 50 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q10 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q194) (RankCircuits.Cash.L.refute _ _ q194) q9 rfl
                        let q198 := RankCircuits.Cash.Proof.pre q7 100 RankCircuits.Cash.Proof.eps
                        let q199 := q7 ^ 100
                        have q200 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q199)
                        let q202 := q199⁻¹
                        let q205 := RankCircuits.Cash.Proof.pre q202 1 RankCircuits.Cash.Proof.eps
                        let q206 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q205
                        let q207 := RankCircuits.Cash.Proof.pre (Stage.dust p) 1 RankCircuits.Cash.Proof.eps
                        let q208 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q207
                        have q209 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q208
                        have q210 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q7 2 _ q24 _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q7 1 q24 _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q7 q24
                          (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7)) q22) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q20) q18
                        have q211 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q210 q16
                        have q212 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q211 q14
                        have q213 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q212 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q12
                        have q214 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q213 q10
                        have q215 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q214 q8
                        have q216 := RankCircuits.Cash.Proof.invOther _ _ _ _ q215 q215 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q202)
                        have q217 := RankCircuits.Cash.L.linkGiven _ _ _ q216 (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                        let q220 := Layer.lift q3
                        let q221 := RankCircuits.Cash.Proof.pre q220 1 RankCircuits.Cash.Proof.eps
                        let q222 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q221
                        have q223 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q222
                        have q224 := @RankCircuits.Cash.L.linkOne ℝ q5 RankCircuits.Cash.L.Rules.realLaw
                        have q225 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q226 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q222 (RankCircuits.Cash.Proof.leaf
                          ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q222 q225 (@RankCircuits.Cash.Proof.azl ℝ q5 q222)
                        have q227 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl
                        have q228 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q229 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q228
                        have q230 := @RankCircuits.Cash.Proof.ajs ℝ q5 q222 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                        have q231 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q220) q229 q230
                        have q232 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q231 (And.left (@Layer.lift_rule p q3))
                        have q233 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q221 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q234 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q225 q233 q178
                        have q235 := RankCircuits.Cash.L.negD _ _ 5 q234 (RankCircuits.Cash.L.packD _ _ q232)
                        have q236 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q221 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q237 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q228 q236 q178
                        let q238 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q222) 1 RankCircuits.Cash.Proof.eps)
                        have q240 := fun (q219 : RankCircuits.Cash.L.D q222 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q223 q224 q226 (@RankCircuits.Cash.Proof.azr ℝ q5 q238) _ 1 5 _ q219 (RankCircuits.Cash.L.packD _ _ q227)
                          (RankCircuits.Cash.L.negD _ _ 6 q237 q235) (@RankCircuits.Cash.L.topD ℝ q5 q238) (@Eq.refl Bool true)
                        let q242 := RankCircuits.Cash.Proof.pre q220 1 q207
                        let q243 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q242
                        have q244 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q243
                        let q246 := Layer.W q3
                        let q247 := RankCircuits.Cash.Proof.pre q246 1 RankCircuits.Cash.Proof.eps
                        let q248 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q247
                        let q250 := RankCircuits.Cash.Proof.pre (Shape.B q2) 1 RankCircuits.Cash.Proof.eps
                        let q251 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q250
                        have q252 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q251
                        have q253 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 3, 1⟩) (⟨3, 0, 1⟩) rfl
                        have q254 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 3, 1⟩ RankCircuits.Cash.Proof.eps) q251 (RankCircuits.Cash.Proof.leaf
                          ⟨3, 0, 1⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q251 q253 (@RankCircuits.Cash.Proof.azl ℝ q5 q251)
                        have q255 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨3, 0, 1⟩) rfl
                        have q256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) (⟨3, 0, 1⟩) q6 rfl
                        have q257 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q255 q256 (RankCircuits.Cash.L.packD _ _ q227)
                        have q258 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 2⟩) rfl
                        have q259 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Shape.B q2)
                        have q260 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                        have q261 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        have q262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q6 rfl
                        have q263 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) q262
                        have q264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 1⟩) (⟨3, 0, 1⟩) q6 rfl
                        have q265 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 3) q263 q264
                        have q266 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 3 2) q265
                        have q267 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
                        have q268 := @RankCircuits.Cash.Proof.ajs ℝ q5 q251 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 1⟩ RankCircuits.Cash.Proof.eps)
                        have q269 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q259 (RankCircuits.Cash.Proof.normNeg _ _ _ q266 q267) q268
                        have q270 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q269 (And.left (@Shape.B_rule p q2))
                        have q271 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q250 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q272 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q253 q271 q178
                        have q273 := RankCircuits.Cash.L.negD _ _ 5 q272 (RankCircuits.Cash.L.packD _ _ q270)
                        have q274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 1⟩) (⟨2, 0, 2⟩) (⟨1, 0, 0⟩) q6 rfl
                        have q275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 2⟩) (⟨0, 2, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q250) rfl
                        have q276 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q274 q275 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                        have q277 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q258 q276 q273
                        have q278 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q250 (⟨0, 2, 2⟩) (⟨2, 0, 2⟩) rfl
                        have q279 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q228 q278 q178
                        have q280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) q6 rfl
                        have q281 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 2⟩) (⟨3, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q250) rfl
                        have q282 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 1⟩ RankCircuits.Cash.Proof.eps) q251
                        have q283 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q280 q281 q282
                        have q284 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q255 q283 (RankCircuits.Cash.L.negD _ _ _ q279 q277)
                        have q285 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩)
                          (⟨1, 0, 0⟩) rfl
                        have q286 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                          (⟨0, 1, 0⟩) rfl
                        let q287 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q251) 1 RankCircuits.Cash.Proof.eps
                        have q288 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q287 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q289 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q286 q288 q178
                        have q290 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q289 q285 q178
                        have q291 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                          (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q287)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                          (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                        have q292 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                        have q293 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                        have q294 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl
                        have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 1⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) q6 rfl
                        have q296 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q292 q293 q255 q294 q295 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q285 (@RankCircuits.Cash.Proof.azr ℝ _ _))
                        have q297 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                          (⟨0, 1, 0⟩) rfl
                        have q298 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩)
                          (⟨1, 0, 0⟩) rfl
                        let q299 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q287
                        have q300 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q298 (@RankCircuits.Cash.Proof.azl ℝ q5 q299)
                        have q301 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q300 q297 (@RankCircuits.Cash.Proof.azr ℝ q5 q299)
                        have q303 := fun (q249 : RankCircuits.Cash.L.D q251 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q252 q296 q254 q301 _ _ _ 7 q249 q257 q284 (RankCircuits.Cash.L.negD _ _ _ q290 q291) (@Eq.refl Bool true)
                        let q305 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q246 1 q250)
                        have q306 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q305
                        let q307 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                        have q308 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q307 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q309 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q4) q308
                        have q310 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q307)
                        have q311 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q309 q310
                        have q313 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q307 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q315 := RankCircuits.Cash.Proof.preL q246 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q250)
                        have q316 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q315 rfl
                        have q317 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q246) q259 q316
                        have q318 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q317 q309 (@RankCircuits.Cash.Proof.aj ℝ _ q305 _)
                        have q319 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q318 (@Shape.total_eq p q2 q3)
                        let q320 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q307
                        have q321 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q320
                        have q322 := @RankCircuits.Cash.Proof.left1 ℝ _ q305 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q307) q320 RankCircuits.Cash.Proof.z q305 q313 (@RankCircuits.Cash.Proof.azr ℝ q5 q305)
                        let q323 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q320) 1 RankCircuits.Cash.Proof.eps
                        have q324 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q323 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        let q325 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q305) 1 RankCircuits.Cash.Proof.eps)
                        have q326 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q324 (@RankCircuits.Cash.Proof.azr ℝ q5 q325)
                        have q327 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.node q325 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q323))
                        have q332 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Stage.dust p)
                        have q333 := RankCircuits.Cash.Proof.preL q220 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q207)
                        have q334 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q333 rfl
                        have q335 := @RankCircuits.Cash.Proof.normMul ℝ _ q220 (Stage.dust p) q222 q208 q243 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q220) q332 q334
                        have q336 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q247 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q337 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q246) q336
                        have q338 := @RankCircuits.Cash.Proof.ajs ℝ q5 q243 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q247)
                        have q339 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q335 q337 q338
                        have q340 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q339 (@Layer.W_eq p q3)
                        have q341 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q247 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q342 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q242 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q343 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q247) q243 q248 (RankCircuits.Cash.Proof.leaf
                          ⟨0, 1, 0⟩ q242) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q341 q342 q178
                        have q344 := RankCircuits.Cash.L.negD _ _ 4 q343 (RankCircuits.Cash.L.packD _ _ q340)
                        have q345 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q242 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q346 := @RankCircuits.Cash.Proof.both ℝ _ q248 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q242) (RankCircuits.Cash.Proof.leaf
                          ⟨0, 1, 0⟩ q247) q243 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q336 q345 q178
                        have q347 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q248
                        have q348 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q341 (@RankCircuits.Cash.Proof.azl ℝ q5 q243)
                        let q349 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q248) 1 RankCircuits.Cash.Proof.eps
                        have q350 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q349 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        let q351 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q243) 1 RankCircuits.Cash.Proof.eps)
                        have q352 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q350 (@RankCircuits.Cash.Proof.azr ℝ q5 q351)
                        have q353 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.node q351 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q349))
                        have q359 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q199)
                        have q361 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q178
                        have q362 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q202) q361 (@RankCircuits.Cash.Proof.azr ℝ q5 q206)
                        have q367 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q198 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q368 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q198)
                        have q369 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q215 q367) q368
                        have q372 := fun (q366 : q199 < 0) => have q370 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q369 q366 :); have q371 := (RankCircuits.Cash.L.intersect _ 1 6
                          (RankCircuits.Cash.L.packD _ _ q370) (@RankCircuits.Cash.L.negD ℝ _ _ _ 5 q367 (@RankCircuits.Cash.L.packD ℝ _ _ _ (@RankCircuits.Cash.Proof.hsq ℝ _ _ _ q8))) :); (RankCircuits.Cash.L.botD _ q371 :)
                        have q373 := fun (q358 : RankCircuits.Cash.L.D q206 2) => have q365 := (fun (q360 : 0 ≤ q202) => have q363 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q362 q360 :);
                          have q364 := (RankCircuits.Cash.L.intersect _ 5 _ (RankCircuits.Cash.L.packD _ _ q363) q358 :); (RankCircuits.Cash.L.botD _ q364 :) :); (Or.elim q359 q365 q372 :)
                        have q374 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q205) (@Eq.refl Bool true)
                        have q375 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 q202 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q206 q206 (@RankCircuits.Cash.Proof.normOne ℝ q5)
                          (@RankCircuits.Cash.Proof.normAtom ℝ q5 q202) q374
                        have q376 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 q199) q375
                        have q377 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q207 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q378 := @RankCircuits.Cash.Proof.aj ℝ q5 q206 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q207)
                        have q379 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q376 (RankCircuits.Cash.Proof.normNeg _ _ _ q332 q377) q378
                        have q380 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q379 (Stage.dust_eq p)
                        have q381 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q205 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q382 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q207 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q383 := @RankCircuits.Cash.Proof.both ℝ _ q206 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q207) (RankCircuits.Cash.Proof.leaf
                          ⟨0, 1, 0⟩ q205) q208 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q381 q382 q178
                        have q384 := RankCircuits.Cash.L.negD _ _ 4 q383 (RankCircuits.Cash.L.packD _ _ q380)
                        have q385 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q205 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q386 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q205) q208 q206 RankCircuits.Cash.Proof.z q208 q385 (@RankCircuits.Cash.Proof.azl ℝ q5 q208)
                        let q387 := RankCircuits.Cash.Proof.pre (Real.log q199⁻¹) 1 RankCircuits.Cash.Proof.eps
                        have q388 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q387 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        let q389 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q208) 1 RankCircuits.Cash.Proof.eps
                        have q390 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q389)
                        have q391 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q388 q390
                        have q392 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q387 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q393 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q389 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q394 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q387) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q389) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q387) (RankCircuits.Cash.Proof.leaf
                          ⟨1, 0, 0⟩ q389) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q392 q393 q178
                        have q395 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q387) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q389))
                        have q397 := fun (q357 : RankCircuits.Cash.L.D q208 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q209 q217 q386 q391 _ _ 4 7 q357 (RankCircuits.Cash.L.refute _ _ q373) q384
                          (RankCircuits.Cash.L.negD _ _ _ q394 q395) (@Eq.refl Bool true)
                        have q399 := fun (q356 : RankCircuits.Cash.L.D q243 2) => RankCircuits.Cash.L.Product.conflict _ _ _ q334 _ _ _ (RankCircuits.Cash.L.refute _ _ q240) (RankCircuits.Cash.L.refute _ _ q397) q356 rfl
                        have q415 := fun (q1 : ¬0 < q4) => have q312 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q311 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                          have q314 := (RankCircuits.Cash.L.negD _ _ 5 q313 (RankCircuits.Cash.L.packD _ _ q312) :); have q329 := (fun (q304 : RankCircuits.Cash.L.D q305 1) =>
                          RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q306 q321 q322 q326 _ 6 4 _ q304 q314 (RankCircuits.Cash.L.packD _ _ q319) q327 (@Eq.refl Bool true) :); have q331 := (fun (q245 : RankCircuits.Cash.L.D q248 1) =>
                          RankCircuits.Cash.L.Product.conflict _ _ _ q316 _ _ _ q245 (RankCircuits.Cash.L.refute _ _ q303) (RankCircuits.Cash.L.refute _ _ q329) (@Eq.refl Bool true) :); have q355 := (fun
                          (q241 : RankCircuits.Cash.L.D q243 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q244 q347 q348 q352 _ _ 4 _ q241 (RankCircuits.Cash.L.refute _ _ q331) (RankCircuits.Cash.L.negD _ _ 4 q346 q344) q353
                          (@Eq.refl Bool true) :); have q400 := (RankCircuits.Cash.L.intersect _ _ _ (RankCircuits.Cash.L.refute _ _ q355) (RankCircuits.Cash.L.refute _ _ q399) :); have q402 := (fun (q218 : RankCircuits.Cash.L.D q208 3) =>
                          RankCircuits.Cash.L.Product.conflict _ _ _ q334 _ _ _ (RankCircuits.Cash.L.refute _ _ q240) q218 q400 (@Eq.refl Bool true) :); have q404 := (fun (q204 : RankCircuits.Cash.L.D q206 3) =>
                          RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q209 q217 q386 q391 _ _ 4 7 (RankCircuits.Cash.L.refute _ _ q402) q204 q384 (RankCircuits.Cash.L.negD _ _ _ q394 q395) (@Eq.refl Bool true) :);
                          have q405 := (@RankCircuits.Cash.L.weaken ℝ _ q206 4 6 rfl (RankCircuits.Cash.L.refute _ _ q404) :); have q407 := (fun (q201 : 0 < q202) =>
                          have q203 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q202 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q202)
                          (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q178) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q201 :); have q406 := (RankCircuits.Cash.L.intersect _ 1 _
                          (RankCircuits.Cash.L.packD _ _ q203) q405 :); (RankCircuits.Cash.L.botD _ q406 :) :); have q412 := (fun (q197 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q198) 1) => have q411 := (fun
                          (q408 : q199 ≤ 0) => have q409 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q369 q408 :); have q410 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q409)
                          (RankCircuits.Cash.L.negD _ _ _ q367 q197) :); (RankCircuits.Cash.L.botD _ q410 :) :); (Or.elim (And.left (And.right q200)) q407 q411 :) :); have q413 := (RankCircuits.Cash.L.intersect _ _ 5
                          (RankCircuits.Cash.L.refute _ _ q412) (@RankCircuits.Cash.L.packD ℝ _ _ _ (@RankCircuits.Cash.Proof.hsq ℝ _ _ _ q8)) :);
                          (RankCircuits.Cash.L.Product.conflict _ _ _ q8 _ _ _ (RankCircuits.Cash.L.refute _ _ q196) (RankCircuits.Cash.L.refute _ _ q196) q413 rfl :)
                        exact Classical.byContradiction q415))
  rw [mul_left_comm _ (1-p.e.margin)]
  exact h i

theorem core_z {j : f.Patch} {z}
    (h : (((f.lamp σ b).rz j).core p.e.margin).Mem z) :
    Inside ((1-p.e.margin)*f.r.row) (f.r.cz σ j.2) (f.normZ b.1.1 z) := by
  intro i
  apply div_center (by (set_option backward.isDefEq.respectTransparency false in
                        let q2 := f.s.toShape
                        let q3 := b.1.fst
                        let q4 := Shape.total q2 q3
                        let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                        have q6 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                        let q7 := (Stage.e p).zmin
                        have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 50 50 q6) rfl
                        have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 25 25 q6) rfl
                        have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 24 1 q6) rfl
                        have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 12 12 q6) rfl
                        have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 6 6 q6) rfl
                        have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 3 3 q6) rfl
                        have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 1 q6) rfl
                        have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q6) rfl
                        let q24 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps)
                        have q25 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q24
                        let q26 := (Stage.e p).s
                        have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 2 1 q6) rfl
                        have q28 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _))
                          (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 q6) rfl)) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q26) q27
                        have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 3 3 q6) rfl
                        have q30 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q28 q29
                        have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 6 6 q6) rfl
                        have q32 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q30 q31
                        have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 12 12 q6) rfl
                        have q34 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q32 q33
                        have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 24 24 q6) rfl
                        have q36 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q34 q35
                        have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 48 48 q6) rfl
                        have q38 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q36 q37
                        have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 96 1 q6) rfl
                        have q40 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q38 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q26) q39
                        have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 97 97 q6) rfl
                        have q42 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q40 q41
                        have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 194 1 q6) rfl
                        have q44 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q42 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q26) q43
                        have q45 := RankCircuits.Cash.Proof.preB q26 _ _ _ 195 195 q6
                        have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
                        have q47 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q44 q46
                        have q48 := RankCircuits.Cash.Proof.preB q26 _ _ _ 390 390 q6
                        have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                        have q50 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q47 q49
                        have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 780 1 q6) rfl
                        have q52 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q50 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q26) q51
                        have q53 := RankCircuits.Cash.Proof.preB q26 _ _ _ 781 781 q6
                        have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
                        have q55 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q52 q54
                        have q56 := RankCircuits.Cash.Proof.preB q26 _ _ _ 1562 1562 q6
                        have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
                        have q58 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q55 q57
                        have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 3124 1 q6) rfl
                        have q60 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q58 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q26) q59
                        have q61 := RankCircuits.Cash.Proof.preB q26 _ _ _ 3125 3125 q6
                        have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
                        have q63 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q60 q62
                        have q64 := RankCircuits.Cash.Proof.preB q26 _ _ _ 6250 6250 q6
                        have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
                        have q66 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q63 q65
                        have q67 := RankCircuits.Cash.Proof.preB q26 _ _ _ 12500 12500 q6
                        have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
                        have q69 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q66 q68
                        have q70 := RankCircuits.Cash.Proof.preB q26 _ _ _ 25000 25000 q6
                        have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
                        have q72 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q69 q71
                        have q73 := RankCircuits.Cash.Proof.preB q26 _ _ _ 50000 50000 q6
                        have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
                        have q75 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q72 q74
                        let q76 := q26 ^ 100000
                        let q77 := q76⁻¹
                        have q78 := RankCircuits.Cash.Proof.invOther _ _ _ _ q75 q75 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q77)
                        have q79 := RankCircuits.Cash.L.linkGiven _ _ _ q78 (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                        let q81 := RankCircuits.Cash.Proof.pre q77 1 RankCircuits.Cash.Proof.eps
                        have q82 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q76)
                        let q88 := RankCircuits.Cash.Proof.pre q26 100000 RankCircuits.Cash.Proof.eps
                        have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q90 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q88)
                        have q91 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q75 q89) q90
                        have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 1 1 q6) rfl
                        have q115 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q26 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q26)
                          (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (Stage.s_rule p))
                        have q117 := fun (q113 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q114 1 1 _
                          (RankCircuits.Cash.L.packD _ _ q115) (RankCircuits.Cash.L.packD _ _ q115) q113 rfl
                        have q119 := fun (q112 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 3 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q27 _ 1 _
                          (RankCircuits.Cash.L.refute _ _ q117) (RankCircuits.Cash.L.packD _ _ q115) q112 rfl
                        have q121 := fun (q111 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 6 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q29 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q119) (RankCircuits.Cash.L.refute _ _ q119) q111 rfl
                        have q123 := fun (q110 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 12 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q31 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q121) (RankCircuits.Cash.L.refute _ _ q121) q110 rfl
                        have q125 := fun (q109 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 24 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q33 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q123) (RankCircuits.Cash.L.refute _ _ q123) q109 rfl
                        have q127 := fun (q108 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 48 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q35 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q125) (RankCircuits.Cash.L.refute _ _ q125) q108 rfl
                        have q129 := fun (q107 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 96 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q37 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q127) (RankCircuits.Cash.L.refute _ _ q127) q107 rfl
                        have q131 := fun (q106 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 97 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q39 _ 1 _
                          (RankCircuits.Cash.L.refute _ _ q129) (RankCircuits.Cash.L.packD _ _ q115) q106 rfl
                        have q133 := fun (q105 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 194 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q41 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q131) (RankCircuits.Cash.L.refute _ _ q131) q105 rfl
                        have q135 := fun (q104 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 195 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q43 _ 1 _
                          (RankCircuits.Cash.L.refute _ _ q133) (RankCircuits.Cash.L.packD _ _ q115) q104 rfl
                        have q137 := fun (q103 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 390 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q46 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q135) (RankCircuits.Cash.L.refute _ _ q135) q103 rfl
                        have q139 := fun (q102 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 780 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q49 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q137) (RankCircuits.Cash.L.refute _ _ q137) q102 rfl
                        have q141 := fun (q101 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 781 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q51 _ 1 _
                          (RankCircuits.Cash.L.refute _ _ q139) (RankCircuits.Cash.L.packD _ _ q115) q101 rfl
                        have q143 := fun (q100 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 1562 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q54 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q141) (RankCircuits.Cash.L.refute _ _ q141) q100 rfl
                        have q145 := fun (q99 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 3124 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q57 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q143) (RankCircuits.Cash.L.refute _ _ q143) q99 rfl
                        have q147 := fun (q98 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 3125 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q59 _ 1 _
                          (RankCircuits.Cash.L.refute _ _ q145) (RankCircuits.Cash.L.packD _ _ q115) q98 rfl
                        have q149 := fun (q97 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 6250 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q62 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q147) (RankCircuits.Cash.L.refute _ _ q147) q97 rfl
                        have q151 := fun (q96 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 12500 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q65 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q149) (RankCircuits.Cash.L.refute _ _ q149) q96 rfl
                        have q153 := fun (q95 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 25000 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q68 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q151) (RankCircuits.Cash.L.refute _ _ q151) q95 rfl
                        have q155 := fun (q94 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 50000 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q71 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q153) (RankCircuits.Cash.L.refute _ _ q153) q94 rfl
                        have q157 := fun (q93 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q88) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q74 _ _ _ (RankCircuits.Cash.L.refute _ _ q155)
                          (RankCircuits.Cash.L.refute _ _ q155) q93 rfl
                        have q158 := RankCircuits.Cash.L.negD _ _ _ q89 (RankCircuits.Cash.L.refute _ _ q157)
                        have q160 := fun (q87 : q76 ≤ 0) => have q92 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q91 q87 :); have q159 := (RankCircuits.Cash.L.intersect _ 5 2
                          (RankCircuits.Cash.L.packD _ _ q92) q158 :); (RankCircuits.Cash.L.botD _ q159 :)
                        have q161 := fun (q80 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81) 6) => have q86 := (fun (q83 : 0 < q77) => have q84 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _
                          (@RankCircuits.Cash.Proof.normSub ℝ _ q77 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q77) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _)
                          (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q83 :); have q85 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q84) q80 :);
                          (RankCircuits.Cash.L.botD _ q85 :) :); (Or.elim (And.left (And.right q82)) q86 q160 :)
                        have q162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q81) (@Eq.refl Bool true)
                        have q163 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 q77 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81)
                          (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q77) q162
                        have q164 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 q76) q163
                        have q165 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q166 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q76) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q81) q164 q165
                        have q167 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q166 (@RankCircuits.Cash.Proof.aj ℝ _ q24 _)
                        have q168 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q167 (Stage.zmin_rule p)
                        have q169 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q170 := @RankCircuits.Cash.Proof.left1 ℝ _ q24 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q81) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81) RankCircuits.Cash.Proof.z q24 q169 (@RankCircuits.Cash.Proof.azr ℝ q5 q24)
                        let q171 := RankCircuits.Cash.Proof.pre (Real.log q76⁻¹) 1 RankCircuits.Cash.Proof.eps
                        have q172 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q171 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        let q173 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q24) 1 RankCircuits.Cash.Proof.eps
                        have q174 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q173)
                        have q175 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q172 q174
                        have q176 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q171 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q177 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q173 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q178 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                        have q179 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q171) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q173) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q171) (RankCircuits.Cash.Proof.leaf
                          ⟨1, 0, 0⟩ q173) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q176 q177 q178
                        have q180 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q171) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q173))
                        have q182 := fun (q23 : RankCircuits.Cash.L.D q24 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q25 q79 q170 q175 _ _ 5 7 q23 (RankCircuits.Cash.L.refute _ _ q161) (RankCircuits.Cash.L.packD _ _ q168)
                          (RankCircuits.Cash.L.negD _ _ _ q179 q180) (@Eq.refl Bool true)
                        have q184 := fun (q21 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q22 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q182) (RankCircuits.Cash.L.refute _ _ q182) q21 rfl
                        have q186 := fun (q19 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 3 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q184) (RankCircuits.Cash.L.refute _ _ q182) q19 rfl
                        have q188 := fun (q17 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 6 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q18 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q186) (RankCircuits.Cash.L.refute _ _ q186) q17 rfl
                        have q190 := fun (q15 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 12 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q16 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q188) (RankCircuits.Cash.L.refute _ _ q188) q15 rfl
                        have q192 := fun (q13 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 24 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q14 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q190) (RankCircuits.Cash.L.refute _ _ q190) q13 rfl
                        have q194 := fun (q11 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 25 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q12 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q192) (RankCircuits.Cash.L.refute _ _ q182) q11 rfl
                        have q196 := fun (q9 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 50 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q10 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q194) (RankCircuits.Cash.L.refute _ _ q194) q9 rfl
                        let q198 := RankCircuits.Cash.Proof.pre q7 100 RankCircuits.Cash.Proof.eps
                        let q199 := q7 ^ 100
                        have q200 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q199)
                        let q202 := q199⁻¹
                        let q205 := RankCircuits.Cash.Proof.pre q202 1 RankCircuits.Cash.Proof.eps
                        let q206 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q205
                        let q207 := RankCircuits.Cash.Proof.pre (Stage.dust p) 1 RankCircuits.Cash.Proof.eps
                        let q208 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q207
                        have q209 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q208
                        have q210 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q7 2 _ q24 _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q7 1 q24 _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q7 q24
                          (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7)) q22) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q20) q18
                        have q211 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q210 q16
                        have q212 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q211 q14
                        have q213 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q212 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q12
                        have q214 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q213 q10
                        have q215 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q214 q8
                        have q216 := RankCircuits.Cash.Proof.invOther _ _ _ _ q215 q215 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q202)
                        have q217 := RankCircuits.Cash.L.linkGiven _ _ _ q216 (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                        let q220 := Layer.lift q3
                        let q221 := RankCircuits.Cash.Proof.pre q220 1 RankCircuits.Cash.Proof.eps
                        let q222 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q221
                        have q223 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q222
                        have q224 := @RankCircuits.Cash.L.linkOne ℝ q5 RankCircuits.Cash.L.Rules.realLaw
                        have q225 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q226 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q222 (RankCircuits.Cash.Proof.leaf
                          ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q222 q225 (@RankCircuits.Cash.Proof.azl ℝ q5 q222)
                        have q227 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl
                        have q228 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q229 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q228
                        have q230 := @RankCircuits.Cash.Proof.ajs ℝ q5 q222 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                        have q231 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q220) q229 q230
                        have q232 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q231 (And.left (@Layer.lift_rule p q3))
                        have q233 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q221 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q234 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q225 q233 q178
                        have q235 := RankCircuits.Cash.L.negD _ _ 5 q234 (RankCircuits.Cash.L.packD _ _ q232)
                        have q236 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q221 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q237 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q228 q236 q178
                        let q238 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q222) 1 RankCircuits.Cash.Proof.eps)
                        have q240 := fun (q219 : RankCircuits.Cash.L.D q222 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q223 q224 q226 (@RankCircuits.Cash.Proof.azr ℝ q5 q238) _ 1 5 _ q219 (RankCircuits.Cash.L.packD _ _ q227)
                          (RankCircuits.Cash.L.negD _ _ 6 q237 q235) (@RankCircuits.Cash.L.topD ℝ q5 q238) (@Eq.refl Bool true)
                        let q242 := RankCircuits.Cash.Proof.pre q220 1 q207
                        let q243 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q242
                        have q244 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q243
                        let q246 := Layer.W q3
                        let q247 := RankCircuits.Cash.Proof.pre q246 1 RankCircuits.Cash.Proof.eps
                        let q248 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q247
                        let q250 := RankCircuits.Cash.Proof.pre (Shape.B q2) 1 RankCircuits.Cash.Proof.eps
                        let q251 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q250
                        have q252 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q251
                        have q253 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 3, 1⟩) (⟨3, 0, 1⟩) rfl
                        have q254 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 3, 1⟩ RankCircuits.Cash.Proof.eps) q251 (RankCircuits.Cash.Proof.leaf
                          ⟨3, 0, 1⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q251 q253 (@RankCircuits.Cash.Proof.azl ℝ q5 q251)
                        have q255 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨3, 0, 1⟩) rfl
                        have q256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) (⟨3, 0, 1⟩) q6 rfl
                        have q257 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q255 q256 (RankCircuits.Cash.L.packD _ _ q227)
                        have q258 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 2⟩) rfl
                        have q259 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Shape.B q2)
                        have q260 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                        have q261 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        have q262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q6 rfl
                        have q263 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) q262
                        have q264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 1⟩) (⟨3, 0, 1⟩) q6 rfl
                        have q265 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 3) q263 q264
                        have q266 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 3 2) q265
                        have q267 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
                        have q268 := @RankCircuits.Cash.Proof.ajs ℝ q5 q251 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 1⟩ RankCircuits.Cash.Proof.eps)
                        have q269 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q259 (RankCircuits.Cash.Proof.normNeg _ _ _ q266 q267) q268
                        have q270 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q269 (And.left (@Shape.B_rule p q2))
                        have q271 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q250 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q272 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q253 q271 q178
                        have q273 := RankCircuits.Cash.L.negD _ _ 5 q272 (RankCircuits.Cash.L.packD _ _ q270)
                        have q274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 1⟩) (⟨2, 0, 2⟩) (⟨1, 0, 0⟩) q6 rfl
                        have q275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 2⟩) (⟨0, 2, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q250) rfl
                        have q276 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q274 q275 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                        have q277 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q258 q276 q273
                        have q278 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q250 (⟨0, 2, 2⟩) (⟨2, 0, 2⟩) rfl
                        have q279 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q228 q278 q178
                        have q280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) q6 rfl
                        have q281 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 2⟩) (⟨3, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q250) rfl
                        have q282 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 1⟩ RankCircuits.Cash.Proof.eps) q251
                        have q283 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q280 q281 q282
                        have q284 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q255 q283 (RankCircuits.Cash.L.negD _ _ _ q279 q277)
                        have q285 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩)
                          (⟨1, 0, 0⟩) rfl
                        have q286 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                          (⟨0, 1, 0⟩) rfl
                        let q287 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q251) 1 RankCircuits.Cash.Proof.eps
                        have q288 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q287 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q289 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q286 q288 q178
                        have q290 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q289 q285 q178
                        have q291 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                          (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q287)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                          (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                        have q292 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                        have q293 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                        have q294 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl
                        have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 1⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) q6 rfl
                        have q296 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q292 q293 q255 q294 q295 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q285 (@RankCircuits.Cash.Proof.azr ℝ _ _))
                        have q297 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                          (⟨0, 1, 0⟩) rfl
                        have q298 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩)
                          (⟨1, 0, 0⟩) rfl
                        let q299 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q287
                        have q300 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q298 (@RankCircuits.Cash.Proof.azl ℝ q5 q299)
                        have q301 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q300 q297 (@RankCircuits.Cash.Proof.azr ℝ q5 q299)
                        have q303 := fun (q249 : RankCircuits.Cash.L.D q251 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q252 q296 q254 q301 _ _ _ 7 q249 q257 q284 (RankCircuits.Cash.L.negD _ _ _ q290 q291) (@Eq.refl Bool true)
                        let q305 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q246 1 q250)
                        have q306 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q305
                        let q307 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                        have q308 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q307 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q309 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q4) q308
                        have q310 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q307)
                        have q311 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q309 q310
                        have q313 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q307 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q315 := RankCircuits.Cash.Proof.preL q246 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q250)
                        have q316 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q315 rfl
                        have q317 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q246) q259 q316
                        have q318 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q317 q309 (@RankCircuits.Cash.Proof.aj ℝ _ q305 _)
                        have q319 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q318 (@Shape.total_eq p q2 q3)
                        let q320 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q307
                        have q321 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q320
                        have q322 := @RankCircuits.Cash.Proof.left1 ℝ _ q305 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q307) q320 RankCircuits.Cash.Proof.z q305 q313 (@RankCircuits.Cash.Proof.azr ℝ q5 q305)
                        let q323 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q320) 1 RankCircuits.Cash.Proof.eps
                        have q324 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q323 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        let q325 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q305) 1 RankCircuits.Cash.Proof.eps)
                        have q326 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q324 (@RankCircuits.Cash.Proof.azr ℝ q5 q325)
                        have q327 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.node q325 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q323))
                        have q332 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Stage.dust p)
                        have q333 := RankCircuits.Cash.Proof.preL q220 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q207)
                        have q334 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q333 rfl
                        have q335 := @RankCircuits.Cash.Proof.normMul ℝ _ q220 (Stage.dust p) q222 q208 q243 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q220) q332 q334
                        have q336 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q247 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q337 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q246) q336
                        have q338 := @RankCircuits.Cash.Proof.ajs ℝ q5 q243 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q247)
                        have q339 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q335 q337 q338
                        have q340 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q339 (@Layer.W_eq p q3)
                        have q341 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q247 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q342 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q242 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q343 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q247) q243 q248 (RankCircuits.Cash.Proof.leaf
                          ⟨0, 1, 0⟩ q242) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q341 q342 q178
                        have q344 := RankCircuits.Cash.L.negD _ _ 4 q343 (RankCircuits.Cash.L.packD _ _ q340)
                        have q345 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q242 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q346 := @RankCircuits.Cash.Proof.both ℝ _ q248 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q242) (RankCircuits.Cash.Proof.leaf
                          ⟨0, 1, 0⟩ q247) q243 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q336 q345 q178
                        have q347 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q248
                        have q348 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q341 (@RankCircuits.Cash.Proof.azl ℝ q5 q243)
                        let q349 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q248) 1 RankCircuits.Cash.Proof.eps
                        have q350 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q349 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        let q351 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q243) 1 RankCircuits.Cash.Proof.eps)
                        have q352 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q350 (@RankCircuits.Cash.Proof.azr ℝ q5 q351)
                        have q353 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.node q351 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q349))
                        have q359 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q199)
                        have q361 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q178
                        have q362 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q202) q361 (@RankCircuits.Cash.Proof.azr ℝ q5 q206)
                        have q367 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q198 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q368 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q198)
                        have q369 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q215 q367) q368
                        have q372 := fun (q366 : q199 < 0) => have q370 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q369 q366 :); have q371 := (RankCircuits.Cash.L.intersect _ 1 6
                          (RankCircuits.Cash.L.packD _ _ q370) (@RankCircuits.Cash.L.negD ℝ _ _ _ 5 q367 (@RankCircuits.Cash.L.packD ℝ _ _ _ (@RankCircuits.Cash.Proof.hsq ℝ _ _ _ q8))) :); (RankCircuits.Cash.L.botD _ q371 :)
                        have q373 := fun (q358 : RankCircuits.Cash.L.D q206 2) => have q365 := (fun (q360 : 0 ≤ q202) => have q363 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q362 q360 :);
                          have q364 := (RankCircuits.Cash.L.intersect _ 5 _ (RankCircuits.Cash.L.packD _ _ q363) q358 :); (RankCircuits.Cash.L.botD _ q364 :) :); (Or.elim q359 q365 q372 :)
                        have q374 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q205) (@Eq.refl Bool true)
                        have q375 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 q202 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q206 q206 (@RankCircuits.Cash.Proof.normOne ℝ q5)
                          (@RankCircuits.Cash.Proof.normAtom ℝ q5 q202) q374
                        have q376 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 q199) q375
                        have q377 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q207 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q378 := @RankCircuits.Cash.Proof.aj ℝ q5 q206 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q207)
                        have q379 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q376 (RankCircuits.Cash.Proof.normNeg _ _ _ q332 q377) q378
                        have q380 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q379 (Stage.dust_eq p)
                        have q381 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q205 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q382 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q207 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q383 := @RankCircuits.Cash.Proof.both ℝ _ q206 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q207) (RankCircuits.Cash.Proof.leaf
                          ⟨0, 1, 0⟩ q205) q208 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q381 q382 q178
                        have q384 := RankCircuits.Cash.L.negD _ _ 4 q383 (RankCircuits.Cash.L.packD _ _ q380)
                        have q385 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q205 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q386 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q205) q208 q206 RankCircuits.Cash.Proof.z q208 q385 (@RankCircuits.Cash.Proof.azl ℝ q5 q208)
                        let q387 := RankCircuits.Cash.Proof.pre (Real.log q199⁻¹) 1 RankCircuits.Cash.Proof.eps
                        have q388 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q387 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        let q389 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q208) 1 RankCircuits.Cash.Proof.eps
                        have q390 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q389)
                        have q391 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q388 q390
                        have q392 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q387 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q393 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q389 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q394 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q387) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q389) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q387) (RankCircuits.Cash.Proof.leaf
                          ⟨1, 0, 0⟩ q389) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q392 q393 q178
                        have q395 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q387) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q389))
                        have q397 := fun (q357 : RankCircuits.Cash.L.D q208 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q209 q217 q386 q391 _ _ 4 7 q357 (RankCircuits.Cash.L.refute _ _ q373) q384
                          (RankCircuits.Cash.L.negD _ _ _ q394 q395) (@Eq.refl Bool true)
                        have q399 := fun (q356 : RankCircuits.Cash.L.D q243 2) => RankCircuits.Cash.L.Product.conflict _ _ _ q334 _ _ _ (RankCircuits.Cash.L.refute _ _ q240) (RankCircuits.Cash.L.refute _ _ q397) q356 rfl
                        have q415 := fun (q1 : ¬0 < q4) => have q312 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q311 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                          have q314 := (RankCircuits.Cash.L.negD _ _ 5 q313 (RankCircuits.Cash.L.packD _ _ q312) :); have q329 := (fun (q304 : RankCircuits.Cash.L.D q305 1) =>
                          RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q306 q321 q322 q326 _ 6 4 _ q304 q314 (RankCircuits.Cash.L.packD _ _ q319) q327 (@Eq.refl Bool true) :); have q331 := (fun (q245 : RankCircuits.Cash.L.D q248 1) =>
                          RankCircuits.Cash.L.Product.conflict _ _ _ q316 _ _ _ q245 (RankCircuits.Cash.L.refute _ _ q303) (RankCircuits.Cash.L.refute _ _ q329) (@Eq.refl Bool true) :); have q355 := (fun
                          (q241 : RankCircuits.Cash.L.D q243 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q244 q347 q348 q352 _ _ 4 _ q241 (RankCircuits.Cash.L.refute _ _ q331) (RankCircuits.Cash.L.negD _ _ 4 q346 q344) q353
                          (@Eq.refl Bool true) :); have q400 := (RankCircuits.Cash.L.intersect _ _ _ (RankCircuits.Cash.L.refute _ _ q355) (RankCircuits.Cash.L.refute _ _ q399) :); have q402 := (fun (q218 : RankCircuits.Cash.L.D q208 3) =>
                          RankCircuits.Cash.L.Product.conflict _ _ _ q334 _ _ _ (RankCircuits.Cash.L.refute _ _ q240) q218 q400 (@Eq.refl Bool true) :); have q404 := (fun (q204 : RankCircuits.Cash.L.D q206 3) =>
                          RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q209 q217 q386 q391 _ _ 4 7 (RankCircuits.Cash.L.refute _ _ q402) q204 q384 (RankCircuits.Cash.L.negD _ _ _ q394 q395) (@Eq.refl Bool true) :);
                          have q405 := (@RankCircuits.Cash.L.weaken ℝ _ q206 4 6 rfl (RankCircuits.Cash.L.refute _ _ q404) :); have q407 := (fun (q201 : 0 < q202) =>
                          have q203 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q202 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q202)
                          (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q178) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q201 :); have q406 := (RankCircuits.Cash.L.intersect _ 1 _
                          (RankCircuits.Cash.L.packD _ _ q203) q405 :); (RankCircuits.Cash.L.botD _ q406 :) :); have q412 := (fun (q197 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q198) 1) => have q411 := (fun
                          (q408 : q199 ≤ 0) => have q409 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q369 q408 :); have q410 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q409)
                          (RankCircuits.Cash.L.negD _ _ _ q367 q197) :); (RankCircuits.Cash.L.botD _ q410 :) :); (Or.elim (And.left (And.right q200)) q407 q411 :) :); have q413 := (RankCircuits.Cash.L.intersect _ _ 5
                          (RankCircuits.Cash.L.refute _ _ q412) (@RankCircuits.Cash.L.packD ℝ _ _ _ (@RankCircuits.Cash.Proof.hsq ℝ _ _ _ q8)) :);
                          (RankCircuits.Cash.L.Product.conflict _ _ _ q8 _ _ _ (RankCircuits.Cash.L.refute _ _ q196) (RankCircuits.Cash.L.refute _ _ q196) q413 rfl :)
                        exact Classical.byContradiction q415))
  change |z i - f.baseZ σ b.1.1 j i| ≤ _
  rw [base_eq,mul_left_comm _ (1-p.e.margin),← f.row_eq]
  exact h i

theorem core_y_shift {u : f.r.YID} {y}
    (h : (((f.lamp σ b).ry u).core p.e.margin).Mem y) (i) :
    |y i - f.sparkCenter b.1.1 u i| ≤ (1-p.e.margin)*f.spark b.1.1/2 := by
  rw [f.span_eq]
  exact h i

theorem core_y {u : f.r.YID} {y}
    (h : (((f.lamp σ b).ry u).core p.e.margin).Mem y) :
    Inside ((1-p.e.margin)*f.r.span) (f.r.cy u) (f.normY b.1.1 y) := by
  intro i
  apply div_center (by (set_option backward.isDefEq.respectTransparency false in
                        let q2 := f.s.toShape
                        let q3 := b.1.fst
                        let q4 := Shape.total q2 q3
                        let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                        have q6 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                        let q7 := (Stage.e p).zmin
                        have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 50 50 q6) rfl
                        have q10 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 25 25 q6) rfl
                        have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 24 1 q6) rfl
                        have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 12 12 q6) rfl
                        have q16 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 6 6 q6) rfl
                        have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 3 3 q6) rfl
                        have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 2 1 q6) rfl
                        have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q7 _ _ _ 1 1 q6) rfl
                        let q24 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 1 RankCircuits.Cash.Proof.eps)
                        have q25 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q24
                        let q26 := (Stage.e p).s
                        have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 2 1 q6) rfl
                        have q28 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ (@RankCircuits.Cash.Proof.powDouble ℝ _ _ 1 _ _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _))
                          (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preB ℝ _ _ _ _ _ 1 1 q6) rfl)) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q26) q27
                        have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 3 3 q6) rfl
                        have q30 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q28 q29
                        have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 6 6 q6) rfl
                        have q32 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q30 q31
                        have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 12 12 q6) rfl
                        have q34 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q32 q33
                        have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 24 24 q6) rfl
                        have q36 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q34 q35
                        have q37 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 48 48 q6) rfl
                        have q38 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q36 q37
                        have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 96 1 q6) rfl
                        have q40 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q38 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q26) q39
                        have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 97 97 q6) rfl
                        have q42 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q40 q41
                        have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 194 1 q6) rfl
                        have q44 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q42 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q26) q43
                        have q45 := RankCircuits.Cash.Proof.preB q26 _ _ _ 195 195 q6
                        have q46 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q45 rfl
                        have q47 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q44 q46
                        have q48 := RankCircuits.Cash.Proof.preB q26 _ _ _ 390 390 q6
                        have q49 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q48 rfl
                        have q50 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q47 q49
                        have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 780 1 q6) rfl
                        have q52 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q50 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q26) q51
                        have q53 := RankCircuits.Cash.Proof.preB q26 _ _ _ 781 781 q6
                        have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q53 rfl
                        have q55 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q52 q54
                        have q56 := RankCircuits.Cash.Proof.preB q26 _ _ _ 1562 1562 q6
                        have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 rfl
                        have q58 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q55 q57
                        have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 3124 1 q6) rfl
                        have q60 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q58 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q26) q59
                        have q61 := RankCircuits.Cash.Proof.preB q26 _ _ _ 3125 3125 q6
                        have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
                        have q63 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q60 q62
                        have q64 := RankCircuits.Cash.Proof.preB q26 _ _ _ 6250 6250 q6
                        have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
                        have q66 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q63 q65
                        have q67 := RankCircuits.Cash.Proof.preB q26 _ _ _ 12500 12500 q6
                        have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
                        have q69 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q66 q68
                        have q70 := RankCircuits.Cash.Proof.preB q26 _ _ _ 25000 25000 q6
                        have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
                        have q72 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q69 q71
                        have q73 := RankCircuits.Cash.Proof.preB q26 _ _ _ 50000 50000 q6
                        have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
                        have q75 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q72 q74
                        let q76 := q26 ^ 100000
                        let q77 := q76⁻¹
                        have q78 := RankCircuits.Cash.Proof.invOther _ _ _ _ q75 q75 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q77)
                        have q79 := RankCircuits.Cash.L.linkGiven _ _ _ q78 (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                        let q81 := RankCircuits.Cash.Proof.pre q77 1 RankCircuits.Cash.Proof.eps
                        have q82 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q76)
                        let q88 := RankCircuits.Cash.Proof.pre q26 100000 RankCircuits.Cash.Proof.eps
                        have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q88 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q90 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q88)
                        have q91 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q75 q89) q90
                        have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q26 _ _ _ 1 1 q6) rfl
                        have q115 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q26 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q26)
                          (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (And.left (Stage.s_rule p))
                        have q117 := fun (q113 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q114 1 1 _
                          (RankCircuits.Cash.L.packD _ _ q115) (RankCircuits.Cash.L.packD _ _ q115) q113 rfl
                        have q119 := fun (q112 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 3 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q27 _ 1 _
                          (RankCircuits.Cash.L.refute _ _ q117) (RankCircuits.Cash.L.packD _ _ q115) q112 rfl
                        have q121 := fun (q111 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 6 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q29 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q119) (RankCircuits.Cash.L.refute _ _ q119) q111 rfl
                        have q123 := fun (q110 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 12 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q31 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q121) (RankCircuits.Cash.L.refute _ _ q121) q110 rfl
                        have q125 := fun (q109 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 24 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q33 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q123) (RankCircuits.Cash.L.refute _ _ q123) q109 rfl
                        have q127 := fun (q108 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 48 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q35 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q125) (RankCircuits.Cash.L.refute _ _ q125) q108 rfl
                        have q129 := fun (q107 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 96 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q37 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q127) (RankCircuits.Cash.L.refute _ _ q127) q107 rfl
                        have q131 := fun (q106 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 97 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q39 _ 1 _
                          (RankCircuits.Cash.L.refute _ _ q129) (RankCircuits.Cash.L.packD _ _ q115) q106 rfl
                        have q133 := fun (q105 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 194 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q41 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q131) (RankCircuits.Cash.L.refute _ _ q131) q105 rfl
                        have q135 := fun (q104 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 195 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q43 _ 1 _
                          (RankCircuits.Cash.L.refute _ _ q133) (RankCircuits.Cash.L.packD _ _ q115) q104 rfl
                        have q137 := fun (q103 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 390 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q46 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q135) (RankCircuits.Cash.L.refute _ _ q135) q103 rfl
                        have q139 := fun (q102 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 780 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q49 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q137) (RankCircuits.Cash.L.refute _ _ q137) q102 rfl
                        have q141 := fun (q101 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 781 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q51 _ 1 _
                          (RankCircuits.Cash.L.refute _ _ q139) (RankCircuits.Cash.L.packD _ _ q115) q101 rfl
                        have q143 := fun (q100 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 1562 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q54 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q141) (RankCircuits.Cash.L.refute _ _ q141) q100 rfl
                        have q145 := fun (q99 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 3124 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q57 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q143) (RankCircuits.Cash.L.refute _ _ q143) q99 rfl
                        have q147 := fun (q98 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 3125 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q59 _ 1 _
                          (RankCircuits.Cash.L.refute _ _ q145) (RankCircuits.Cash.L.packD _ _ q115) q98 rfl
                        have q149 := fun (q97 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 6250 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q62 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q147) (RankCircuits.Cash.L.refute _ _ q147) q97 rfl
                        have q151 := fun (q96 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 12500 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q65 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q149) (RankCircuits.Cash.L.refute _ _ q149) q96 rfl
                        have q153 := fun (q95 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 25000 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q68 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q151) (RankCircuits.Cash.L.refute _ _ q151) q95 rfl
                        have q155 := fun (q94 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q26 50000 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q71 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q153) (RankCircuits.Cash.L.refute _ _ q153) q94 rfl
                        have q157 := fun (q93 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q88) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q74 _ _ _ (RankCircuits.Cash.L.refute _ _ q155)
                          (RankCircuits.Cash.L.refute _ _ q155) q93 rfl
                        have q158 := RankCircuits.Cash.L.negD _ _ _ q89 (RankCircuits.Cash.L.refute _ _ q157)
                        have q160 := fun (q87 : q76 ≤ 0) => have q92 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q91 q87 :); have q159 := (RankCircuits.Cash.L.intersect _ 5 2
                          (RankCircuits.Cash.L.packD _ _ q92) q158 :); (RankCircuits.Cash.L.botD _ q159 :)
                        have q161 := fun (q80 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81) 6) => have q86 := (fun (q83 : 0 < q77) => have q84 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _
                          (@RankCircuits.Cash.Proof.normSub ℝ _ q77 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q77) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _)
                          (@RankCircuits.Cash.Proof.azl ℝ _ _)) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q83 :); have q85 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q84) q80 :);
                          (RankCircuits.Cash.L.botD _ q85 :) :); (Or.elim (And.left (And.right q82)) q86 q160 :)
                        have q162 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q81) (@Eq.refl Bool true)
                        have q163 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 q77 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81)
                          (@RankCircuits.Cash.Proof.normOne ℝ q5) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q77) q162
                        have q164 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 q76) q163
                        have q165 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q81 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q166 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q76) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q81) q164 q165
                        have q167 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q166 (@RankCircuits.Cash.Proof.aj ℝ _ q24 _)
                        have q168 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q167 (Stage.zmin_rule p)
                        have q169 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q81 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q170 := @RankCircuits.Cash.Proof.left1 ℝ _ q24 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q81) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q81) RankCircuits.Cash.Proof.z q24 q169 (@RankCircuits.Cash.Proof.azr ℝ q5 q24)
                        let q171 := RankCircuits.Cash.Proof.pre (Real.log q76⁻¹) 1 RankCircuits.Cash.Proof.eps
                        have q172 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q171 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        let q173 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q24) 1 RankCircuits.Cash.Proof.eps
                        have q174 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q173)
                        have q175 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q172 q174
                        have q176 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q171 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q177 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q173 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q178 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                        have q179 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q171) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q173) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q171) (RankCircuits.Cash.Proof.leaf
                          ⟨1, 0, 0⟩ q173) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q176 q177 q178
                        have q180 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q171) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q173))
                        have q182 := fun (q23 : RankCircuits.Cash.L.D q24 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q25 q79 q170 q175 _ _ 5 7 q23 (RankCircuits.Cash.L.refute _ _ q161) (RankCircuits.Cash.L.packD _ _ q168)
                          (RankCircuits.Cash.L.negD _ _ _ q179 q180) (@Eq.refl Bool true)
                        have q184 := fun (q21 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q22 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q182) (RankCircuits.Cash.L.refute _ _ q182) q21 rfl
                        have q186 := fun (q19 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 3 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q184) (RankCircuits.Cash.L.refute _ _ q182) q19 rfl
                        have q188 := fun (q17 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 6 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q18 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q186) (RankCircuits.Cash.L.refute _ _ q186) q17 rfl
                        have q190 := fun (q15 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 12 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q16 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q188) (RankCircuits.Cash.L.refute _ _ q188) q15 rfl
                        have q192 := fun (q13 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 24 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q14 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q190) (RankCircuits.Cash.L.refute _ _ q190) q13 rfl
                        have q194 := fun (q11 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 25 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q12 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q192) (RankCircuits.Cash.L.refute _ _ q182) q11 rfl
                        have q196 := fun (q9 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q7 50 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q10 _ _ _
                          (RankCircuits.Cash.L.refute _ _ q194) (RankCircuits.Cash.L.refute _ _ q194) q9 rfl
                        let q198 := RankCircuits.Cash.Proof.pre q7 100 RankCircuits.Cash.Proof.eps
                        let q199 := q7 ^ 100
                        have q200 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q199)
                        let q202 := q199⁻¹
                        let q205 := RankCircuits.Cash.Proof.pre q202 1 RankCircuits.Cash.Proof.eps
                        let q206 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q205
                        let q207 := RankCircuits.Cash.Proof.pre (Stage.dust p) 1 RankCircuits.Cash.Proof.eps
                        let q208 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q207
                        have q209 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q208
                        have q210 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q7 2 _ q24 _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q7 1 q24 _ (@RankCircuits.Cash.Proof.normPowOne ℝ _ q7 q24
                          (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7)) q22) (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q20) q18
                        have q211 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q210 q16
                        have q212 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q211 q14
                        have q213 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q212 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q7) q12
                        have q214 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q213 q10
                        have q215 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q214 q8
                        have q216 := RankCircuits.Cash.Proof.invOther _ _ _ _ q215 q215 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q202)
                        have q217 := RankCircuits.Cash.L.linkGiven _ _ _ q216 (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                        let q220 := Layer.lift q3
                        let q221 := RankCircuits.Cash.Proof.pre q220 1 RankCircuits.Cash.Proof.eps
                        let q222 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q221
                        have q223 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q222
                        have q224 := @RankCircuits.Cash.L.linkOne ℝ q5 RankCircuits.Cash.L.Rules.realLaw
                        have q225 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q226 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q222 (RankCircuits.Cash.Proof.leaf
                          ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q222 q225 (@RankCircuits.Cash.Proof.azl ℝ q5 q222)
                        have q227 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl
                        have q228 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q229 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q5) q228
                        have q230 := @RankCircuits.Cash.Proof.ajs ℝ q5 q222 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps)
                        have q231 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q220) q229 q230
                        have q232 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q231 (And.left (@Layer.lift_rule p q3))
                        have q233 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q221 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q234 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q225 q233 q178
                        have q235 := RankCircuits.Cash.L.negD _ _ 5 q234 (RankCircuits.Cash.L.packD _ _ q232)
                        have q236 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q221 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q237 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q228 q236 q178
                        let q238 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q222) 1 RankCircuits.Cash.Proof.eps)
                        have q240 := fun (q219 : RankCircuits.Cash.L.D q222 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q223 q224 q226 (@RankCircuits.Cash.Proof.azr ℝ q5 q238) _ 1 5 _ q219 (RankCircuits.Cash.L.packD _ _ q227)
                          (RankCircuits.Cash.L.negD _ _ 6 q237 q235) (@RankCircuits.Cash.L.topD ℝ q5 q238) (@Eq.refl Bool true)
                        let q242 := RankCircuits.Cash.Proof.pre q220 1 q207
                        let q243 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q242
                        have q244 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q243
                        let q246 := Layer.W q3
                        let q247 := RankCircuits.Cash.Proof.pre q246 1 RankCircuits.Cash.Proof.eps
                        let q248 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q247
                        let q250 := RankCircuits.Cash.Proof.pre (Shape.B q2) 1 RankCircuits.Cash.Proof.eps
                        let q251 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q250
                        have q252 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q251
                        have q253 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 3, 1⟩) (⟨3, 0, 1⟩) rfl
                        have q254 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 3, 1⟩ RankCircuits.Cash.Proof.eps) q251 (RankCircuits.Cash.Proof.leaf
                          ⟨3, 0, 1⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q251 q253 (@RankCircuits.Cash.Proof.azl ℝ q5 q251)
                        have q255 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨3, 0, 1⟩) rfl
                        have q256 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3, 0, 1⟩) (⟨3, 0, 1⟩) q6 rfl
                        have q257 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q255 q256 (RankCircuits.Cash.L.packD _ _ q227)
                        have q258 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 2⟩) rfl
                        have q259 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Shape.B q2)
                        have q260 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                        have q261 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        have q262 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q6 rfl
                        have q263 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 2) q262
                        have q264 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 0⟩) (⟨1, 0, 1⟩) (⟨3, 0, 1⟩) q6 rfl
                        have q265 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 3) q263 q264
                        have q266 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 3 2) q265
                        have q267 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) rfl
                        have q268 := @RankCircuits.Cash.Proof.ajs ℝ q5 q251 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 1⟩ RankCircuits.Cash.Proof.eps)
                        have q269 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q259 (RankCircuits.Cash.Proof.normNeg _ _ _ q266 q267) q268
                        have q270 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q269 (And.left (@Shape.B_rule p q2))
                        have q271 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q250 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q272 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q253 q271 q178
                        have q273 := RankCircuits.Cash.L.negD _ _ 5 q272 (RankCircuits.Cash.L.packD _ _ q270)
                        have q274 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 1⟩) (⟨2, 0, 2⟩) (⟨1, 0, 0⟩) q6 rfl
                        have q275 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 2⟩) (⟨0, 2, 2⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q250) rfl
                        have q276 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q274 q275 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                        have q277 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q258 q276 q273
                        have q278 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q250 (⟨0, 2, 2⟩) (⟨2, 0, 2⟩) rfl
                        have q279 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q228 q278 q178
                        have q280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3, 0, 1⟩) (⟨0, 3, 1⟩) q6 rfl
                        have q281 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 2⟩) (⟨3, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q250) rfl
                        have q282 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 3, 1⟩ RankCircuits.Cash.Proof.eps) q251
                        have q283 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q280 q281 q282
                        have q284 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q255 q283 (RankCircuits.Cash.L.negD _ _ _ q279 q277)
                        have q285 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩)
                          (⟨1, 0, 0⟩) rfl
                        have q286 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                          (⟨0, 1, 0⟩) rfl
                        let q287 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q251) 1 RankCircuits.Cash.Proof.eps
                        have q288 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q287 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q289 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q286 q288 q178
                        have q290 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q289 q285 q178
                        have q291 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                          (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q287)) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                          (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                        have q292 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                        have q293 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                        have q294 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl
                        have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨3, 0, 1⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) q6 rfl
                        have q296 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q292 q293 q255 q294 q295 (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q285 (@RankCircuits.Cash.Proof.azr ℝ _ _))
                        have q297 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                          (⟨0, 1, 0⟩) rfl
                        have q298 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨3, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩)
                          (⟨1, 0, 0⟩) rfl
                        let q299 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q287
                        have q300 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q298 (@RankCircuits.Cash.Proof.azl ℝ q5 q299)
                        have q301 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q300 q297 (@RankCircuits.Cash.Proof.azr ℝ q5 q299)
                        have q303 := fun (q249 : RankCircuits.Cash.L.D q251 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q252 q296 q254 q301 _ _ _ 7 q249 q257 q284 (RankCircuits.Cash.L.negD _ _ _ q290 q291) (@Eq.refl Bool true)
                        let q305 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q246 1 q250)
                        have q306 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q305
                        let q307 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                        have q308 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q307 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q309 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q4) q308
                        have q310 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q307)
                        have q311 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q309 q310
                        have q313 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q307 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q315 := RankCircuits.Cash.Proof.preL q246 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q250)
                        have q316 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q315 rfl
                        have q317 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q246) q259 q316
                        have q318 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q317 q309 (@RankCircuits.Cash.Proof.aj ℝ _ q305 _)
                        have q319 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q318 (@Shape.total_eq p q2 q3)
                        let q320 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q307
                        have q321 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q320
                        have q322 := @RankCircuits.Cash.Proof.left1 ℝ _ q305 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q307) q320 RankCircuits.Cash.Proof.z q305 q313 (@RankCircuits.Cash.Proof.azr ℝ q5 q305)
                        let q323 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q320) 1 RankCircuits.Cash.Proof.eps
                        have q324 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q323 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        let q325 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q305) 1 RankCircuits.Cash.Proof.eps)
                        have q326 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q324 (@RankCircuits.Cash.Proof.azr ℝ q5 q325)
                        have q327 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.node q325 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q323))
                        have q332 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Stage.dust p)
                        have q333 := RankCircuits.Cash.Proof.preL q220 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q207)
                        have q334 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q333 rfl
                        have q335 := @RankCircuits.Cash.Proof.normMul ℝ _ q220 (Stage.dust p) q222 q208 q243 (@RankCircuits.Cash.Proof.normAtom ℝ q5 q220) q332 q334
                        have q336 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q247 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q337 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q246) q336
                        have q338 := @RankCircuits.Cash.Proof.ajs ℝ q5 q243 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q247)
                        have q339 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q335 q337 q338
                        have q340 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q339 (@Layer.W_eq p q3)
                        have q341 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q247 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q342 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q242 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q343 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q247) q243 q248 (RankCircuits.Cash.Proof.leaf
                          ⟨0, 1, 0⟩ q242) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q341 q342 q178
                        have q344 := RankCircuits.Cash.L.negD _ _ 4 q343 (RankCircuits.Cash.L.packD _ _ q340)
                        have q345 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q242 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q346 := @RankCircuits.Cash.Proof.both ℝ _ q248 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q242) (RankCircuits.Cash.Proof.leaf
                          ⟨0, 1, 0⟩ q247) q243 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q336 q345 q178
                        have q347 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q248
                        have q348 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q341 (@RankCircuits.Cash.Proof.azl ℝ q5 q243)
                        let q349 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q248) 1 RankCircuits.Cash.Proof.eps
                        have q350 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q349 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        let q351 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q243) 1 RankCircuits.Cash.Proof.eps)
                        have q352 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q350 (@RankCircuits.Cash.Proof.azr ℝ q5 q351)
                        have q353 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.node q351 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q349))
                        have q359 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q199)
                        have q361 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q178
                        have q362 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q202) q361 (@RankCircuits.Cash.Proof.azr ℝ q5 q206)
                        have q367 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q198 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q368 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q198)
                        have q369 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q215 q367) q368
                        have q372 := fun (q366 : q199 < 0) => have q370 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q369 q366 :); have q371 := (RankCircuits.Cash.L.intersect _ 1 6
                          (RankCircuits.Cash.L.packD _ _ q370) (@RankCircuits.Cash.L.negD ℝ _ _ _ 5 q367 (@RankCircuits.Cash.L.packD ℝ _ _ _ (@RankCircuits.Cash.Proof.hsq ℝ _ _ _ q8))) :); (RankCircuits.Cash.L.botD _ q371 :)
                        have q373 := fun (q358 : RankCircuits.Cash.L.D q206 2) => have q365 := (fun (q360 : 0 ≤ q202) => have q363 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q362 q360 :);
                          have q364 := (RankCircuits.Cash.L.intersect _ 5 _ (RankCircuits.Cash.L.packD _ _ q363) q358 :); (RankCircuits.Cash.L.botD _ q364 :) :); (Or.elim q359 q365 q372 :)
                        have q374 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q5 q205) (@Eq.refl Bool true)
                        have q375 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 q202 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q206 q206 (@RankCircuits.Cash.Proof.normOne ℝ q5)
                          (@RankCircuits.Cash.Proof.normAtom ℝ q5 q202) q374
                        have q376 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 1 q199) q375
                        have q377 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q207 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q378 := @RankCircuits.Cash.Proof.aj ℝ q5 q206 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q207)
                        have q379 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q376 (RankCircuits.Cash.Proof.normNeg _ _ _ q332 q377) q378
                        have q380 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q379 (Stage.dust_eq p)
                        have q381 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q205 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q382 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q207 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q383 := @RankCircuits.Cash.Proof.both ℝ _ q206 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q207) (RankCircuits.Cash.Proof.leaf
                          ⟨0, 1, 0⟩ q205) q208 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q381 q382 q178
                        have q384 := RankCircuits.Cash.L.negD _ _ 4 q383 (RankCircuits.Cash.L.packD _ _ q380)
                        have q385 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q205 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q386 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q205) q208 q206 RankCircuits.Cash.Proof.z q208 q385 (@RankCircuits.Cash.Proof.azl ℝ q5 q208)
                        let q387 := RankCircuits.Cash.Proof.pre (Real.log q199⁻¹) 1 RankCircuits.Cash.Proof.eps
                        have q388 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q387 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        let q389 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q208) 1 RankCircuits.Cash.Proof.eps
                        have q390 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q389)
                        have q391 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q388 q390
                        have q392 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q387 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                        have q393 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q389 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                        have q394 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q387) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q389) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q387) (RankCircuits.Cash.Proof.leaf
                          ⟨1, 0, 0⟩ q389) RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q392 q393 q178
                        have q395 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q387) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q389))
                        have q397 := fun (q357 : RankCircuits.Cash.L.D q208 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q209 q217 q386 q391 _ _ 4 7 q357 (RankCircuits.Cash.L.refute _ _ q373) q384
                          (RankCircuits.Cash.L.negD _ _ _ q394 q395) (@Eq.refl Bool true)
                        have q399 := fun (q356 : RankCircuits.Cash.L.D q243 2) => RankCircuits.Cash.L.Product.conflict _ _ _ q334 _ _ _ (RankCircuits.Cash.L.refute _ _ q240) (RankCircuits.Cash.L.refute _ _ q397) q356 rfl
                        have q415 := fun (q1 : ¬0 < q4) => have q312 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q311 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                          have q314 := (RankCircuits.Cash.L.negD _ _ 5 q313 (RankCircuits.Cash.L.packD _ _ q312) :); have q329 := (fun (q304 : RankCircuits.Cash.L.D q305 1) =>
                          RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q306 q321 q322 q326 _ 6 4 _ q304 q314 (RankCircuits.Cash.L.packD _ _ q319) q327 (@Eq.refl Bool true) :); have q331 := (fun (q245 : RankCircuits.Cash.L.D q248 1) =>
                          RankCircuits.Cash.L.Product.conflict _ _ _ q316 _ _ _ q245 (RankCircuits.Cash.L.refute _ _ q303) (RankCircuits.Cash.L.refute _ _ q329) (@Eq.refl Bool true) :); have q355 := (fun
                          (q241 : RankCircuits.Cash.L.D q243 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q244 q347 q348 q352 _ _ 4 _ q241 (RankCircuits.Cash.L.refute _ _ q331) (RankCircuits.Cash.L.negD _ _ 4 q346 q344) q353
                          (@Eq.refl Bool true) :); have q400 := (RankCircuits.Cash.L.intersect _ _ _ (RankCircuits.Cash.L.refute _ _ q355) (RankCircuits.Cash.L.refute _ _ q399) :); have q402 := (fun (q218 : RankCircuits.Cash.L.D q208 3) =>
                          RankCircuits.Cash.L.Product.conflict _ _ _ q334 _ _ _ (RankCircuits.Cash.L.refute _ _ q240) q218 q400 (@Eq.refl Bool true) :); have q404 := (fun (q204 : RankCircuits.Cash.L.D q206 3) =>
                          RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q209 q217 q386 q391 _ _ 4 7 (RankCircuits.Cash.L.refute _ _ q402) q204 q384 (RankCircuits.Cash.L.negD _ _ _ q394 q395) (@Eq.refl Bool true) :);
                          have q405 := (@RankCircuits.Cash.L.weaken ℝ _ q206 4 6 rfl (RankCircuits.Cash.L.refute _ _ q404) :); have q407 := (fun (q201 : 0 < q202) =>
                          have q203 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q202 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q202)
                          (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q178) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q201 :); have q406 := (RankCircuits.Cash.L.intersect _ 1 _
                          (RankCircuits.Cash.L.packD _ _ q203) q405 :); (RankCircuits.Cash.L.botD _ q406 :) :); have q412 := (fun (q197 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q198) 1) => have q411 := (fun
                          (q408 : q199 ≤ 0) => have q409 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q369 q408 :); have q410 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q409)
                          (RankCircuits.Cash.L.negD _ _ _ q367 q197) :); (RankCircuits.Cash.L.botD _ q410 :) :); (Or.elim (And.left (And.right q200)) q407 q411 :) :); have q413 := (RankCircuits.Cash.L.intersect _ _ 5
                          (RankCircuits.Cash.L.refute _ _ q412) (@RankCircuits.Cash.L.packD ℝ _ _ _ (@RankCircuits.Cash.Proof.hsq ℝ _ _ _ q8)) :);
                          (RankCircuits.Cash.L.Product.conflict _ _ _ q8 _ _ _ (RankCircuits.Cash.L.refute _ _ q196) (RankCircuits.Cash.L.refute _ _ q196) q413 rfl :)
                        exact Classical.byContradiction q415))
  rw [←sub_sub,sub_right_comm,abs_sub_comm,mul_left_comm _ (1-p.e.margin)]
  exact f.core_y_shift σ b h i

end Step
end OAI.NumberTheory.EllipticRank.Geo

-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Low.Render
public import OAI.NumberTheory.EllipticRank.Low.Compiler
public import OAI.NumberTheory.EllipticRank.Rebase.Result

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square

structure Ask (z : Plates false) (r : Scope z.toParams) where
  grid : GridAction z.toSheets
  pages : Pages z
  total : Total z
  W : ℕˢ
  mod : r.L.Mod W
  top : z.C.Zone z.w
  bounded : Bounded z grid W top
  pos : 0 < z.unit
  discount : z.rate.val ≺ₐ[z.h.v] 1
  strict : r.L < z.G
  thin : Oracle.Thin z.G.v
  low : Oracle.Low r.L
  compiler : Pairing z.C z.H z.Q.red z.Q.ht
  room : 1 ≺ₐ[r.L.v] compiler.cold.A

  S : Obj.{0}
  menu : S → z.C.Zone z.w
  legal_menu : Legal menu
  range (i) : z.den ≤ menu i ∧ menu i ≤ top

variable {z : Plates false} {r : Scope z.toParams}

structure Outcome (a : Ask z r) where
  b : KitParts r.drop
  pages : Pages b.out
  render : Render z r b
  discount : b.out.rate.val ≺ₐ[b.out.h.v] 1

  grid : GridAction b.out.toSheets
  menu : a.S → b.out.C.Zone b.out.w
  legal_menu : Legal menu
  menu_matches (i x) : (render.V x).Matches
    (z.restrict (a.menu i) x) (b.out.restrict (menu i) x)
  good (i) : GoodCut z a.grid (a.menu i) → GoodCut b.out grid (menu i)

  top : b.out.C.Zone b.out.w
  top_all (u) : u ≤ top
  bounded : Bounded b.out grid a.W top
  total : Total b.out

  strut (x y M) (h : Descends (z.V x) (z.V y) (a.grid.strut M)) :
    ∃ h' : Descends (b.out.V x) (b.out.V y) (grid.strut M),
      (render.V x).Maps (render.V y) h.hom h'.hom

  ht_MM (s x y A) :
    (b.out.height (b.out.MM s x y A)).val ≤ₐ[r.L.v] (z.height (z.MM s x y A) / z.unit).val

namespace Outcome

variable {a : Ask z r} (o : Outcome a)

abbrev trial : Trial true := ⟨o.b.out,o.pages⟩

abbrev factory (p : PricePage o.b.out) : Factory :=
  ⟨o.trial,o.render.one,o.discount,p⟩

open ScaleSeq

theorem meshSale (q : QuoteSheet) (h : MeshSale z q) (e : r.L = SlackS 600000000) :
    MeshSale o.b.out q := by
  intro j c hx hy A hA
  rw [o.render.one,div_one]
  change _ ≤ₐ[Slack 600000000] z.limit c
  have H := h j hx hy A hA
  have K := o.ht_MM c.s c.x c.y A
  rw [e] at K
  subst c
  (set_option backward.isDefEq.respectTransparency false in
   let qq2 := Slack 600000000
   let qq3 := z.toChassis
   let qq4 := ieval q.ask j
   let qq5 := Scale.R.val (Chassis.height (KitParts.out o.b).toChassis (Plates.MM (KitParts.out o.b) (Quote.s qq4) (Quote.x qq4) (Quote.y qq4) A))
   let qq6 := Params.limit qq3.toParams qq4
   have qq8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := qq8 }
   let qq10 := qq5 - qq6
   let qq11 := max qq10 0
   let qq12 := Tropic.Step.zero qq9
   let qq13 := Tropic.Op.sub qq9 qq11 qq12
   let qq14 := Scale.R.val (Chassis.height qq3 (Plates.MM z (Quote.s qq4) (Quote.x qq4) (Quote.y qq4) A) / Chassis.unit qq3)
   let qq15 := Tropic.Step.one qq9
   let qq16 : (Tropic.Basis qq9) := { base := 29, env := Tropic.fork qq9 7 (Tropic.fork qq9 3 (Tropic.fork qq9 1 (Tropic.fork qq9 0 (fun h => max (qq14 - qq6) 0) fun h => qq15) (Tropic.fork qq9 2 (fun h => qq11) fun h => qq13))
                                        (Tropic.fork qq9 5 (Tropic.fork qq9 4 (fun h => qq10) fun h => qq6) (Tropic.fork qq9 6 (fun h => qq5) fun h => Tropic.Op.sub qq9 qq11 qq10))) (Tropic.fork qq9 11 (Tropic.fork qq9 9 (Tropic.fork qq9 8
     (fun h => qq12) fun h => qq5 - qq14) (Tropic.fork qq9 10 (fun h => qq14) fun h => Tropic.Op.sub qq9 (max (qq5 - qq14) 0) (qq5 - qq14))) (Tropic.fork qq9 13 (Tropic.fork qq9 12 (fun h => max (qq5 - qq14) 0) fun h => qq14 - qq6)
     (Tropic.fork qq9 14 (fun h => Tropic.Op.sub qq9 (max (qq14 - qq6) 0) (qq14 - qq6)) (Tropic.fork qq9 15 (fun h => Tropic.Step.cost qq9 qq2) fun h => qq2)))) }
   have qq17 := Tropic.spot_intro qq9 qq16 7 (Tropic.Op.sub qq9 qq11 qq10) 29 rfl rfl
   have qq18 := Tropic.Lin.radd _ _ _ _ qq17 _ _ (Tropic.spot_intro qq9 qq16 4 qq10 29 rfl rfl) _ _ (Tropic.spot_intro qq9 qq16 2 qq11 29 rfl rfl) (Tropic.Op.subRow qq9 qq11 qq10)
   have qq19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq9 qq16 3 qq13 29 rfl rfl) _ _ (Tropic.spot_intro qq9 qq16 8 qq12 29 rfl rfl) _ _ (Tropic.spot_intro qq9 qq16 2 qq11 29 rfl rfl) (Tropic.Op.subRow qq9 qq11 qq12)
   have qq20 := Tropic.Lin.rzPlus _ _ _ qq18 _ (Tropic.Lin.rzNeg _ _ _ qq19)
   have qq21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq9 _ _ (@Tropic.Lin.radd qq9 _ qq10 _ (@Tropic.spot_intro qq9 _ 4 qq10 29 rfl rfl) qq6 _ (@Tropic.spot_intro qq9 _ 5 qq6 29 rfl rfl) qq5 _
     (@Tropic.spot_intro qq9 _ 6 qq5 29 rfl rfl) (@Tropic.Op.subRow qq9 qq5 qq6))) _ qq20
   have qq22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq9 qq16 _ _ (@Tropic.spot_intro qq9 qq16 9 _ 29 rfl rfl) qq14 _ (@Tropic.spot_intro qq9 qq16 10 qq14 29 rfl rfl) qq5 _ (@Tropic.spot_intro qq9 qq16 6 qq5 29 rfl rfl)
     (@Tropic.Op.subRow qq9 qq5 qq14)) _ (@Tropic.Lin.rzNeg qq9 qq16 _ (@Tropic.Lin.radd qq9 qq16 _ _ (@Tropic.spot_intro qq9 qq16 11 _ 29 rfl rfl) _ _ (@Tropic.spot_intro qq9 qq16 9 _ 29 rfl rfl) _ _
     (@Tropic.spot_intro qq9 qq16 12 _ 29 rfl rfl) (@Tropic.Op.subRow qq9 _ _)))
   have qq23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq9 qq16 _ _ (@Tropic.spot_intro qq9 qq16 13 _ 29 rfl rfl) qq6 _ (@Tropic.spot_intro qq9 qq16 5 qq6 29 rfl rfl) qq14 _ (@Tropic.spot_intro qq9 qq16 10 qq14 29 rfl rfl)
     (@Tropic.Op.subRow qq9 qq14 qq6)) _ (@Tropic.Lin.rzNeg qq9 qq16 _ (@Tropic.Lin.radd qq9 qq16 _ _ (@Tropic.spot_intro qq9 qq16 14 _ 29 rfl rfl) _ _ (@Tropic.spot_intro qq9 qq16 13 _ 29 rfl rfl) _ _
     (@Tropic.spot_intro qq9 qq16 0 _ 29 rfl rfl) (@Tropic.Op.subRow qq9 _ _)))
   have qq24 := Tropic.Lin.rzPlus _ _ _ qq21 _ (Tropic.Lin.rzPlus _ _ _ qq22 _ qq23)
   have qq25 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) qq12)
   have qq26 := Tropic.Lin.ofGood _ _ _ qq13 _ _ _ (Tropic.spot_intro qq9 qq16 8 qq12 29 rfl rfl) qq25
   have qq28 := Tropic.Lin.ofGood _ _ false qq11 false _ _ (Tropic.spot_intro qq9 qq16 8 qq12 29 rfl rfl) rfl
   have qq34 := @Iff.mp _ (¬Tropic.Cmp qq9 (Scale.v (KitParts.out o.b).h) (Scale.v qq3.G) qq15) (@Iff.refl _) (@And.left _ _ (@Settings.on_h _))
   have qq35 := Tropic.Step.cmp_link qq9 (Scale.v (KitParts.out o.b).sharp) (Scale.v qq3.G) qq15 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ qq34)
   let qq46 := Tropic.Step.two qq9
   have qq48 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq9 qq16 1 qq15 29 rfl rfl)
   have qq49 := Tropic.Mag.ofUnit _ _ (Scale.v (SlackS 600000000)) _ (Tropic.Mag.negUnit _ _ _ qq48)
   have qq51 := @Iff.mp _ (¬Tropic.Cmp qq9 (Q 509999999) qq2 qq15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
   have qq52 := Tropic.Mag.ofUnit _ _ (Q 509999999) _ (Tropic.Mag.negUnit _ _ _ qq48)
   have qq55 := fun (qq53 : Tropic.Good qq9 false false qq2) => @Iff.mp (0 < qq2) (¬Tropic.Good qq9 true true qq2) (Tropic.Op.ltNot qq9 qq12 qq2) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero qq9 qq2 true qq53)
   have qq56 := Tropic.Step.cmp_link _ qq46 _ _ (Tropic.Step.cost_lb qq9 qq2) qq55
   have qq61 := Tropic.Mag.ofUnit _ _ (Q 509999999) _ qq48
   have qq63 := fun (qq50 : Tropic.Cmp qq9 qq46 (Tropic.Step.cost qq9 qq2) qq15) => have qq57 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq9 qq16 15 _ 29 rfl rfl) _ _ (Tropic.spot_intro qq9 qq16 1 qq15 29 rfl rfl) qq50 qq56
     (Tropic.Mag.twoMark qq9 (Q 509999999)) :); have qq58 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq9 qq16 15 _ 29 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ qq52 _ qq57) (@Tropic.checked qq9 qq16 _ 29 rfl rfl) :);
     have qq59 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro qq9 qq16 15 _ 29 rfl rfl) qq58 :); have qq60 := (Tropic.Mag.plus _ _ _ _ qq59 _ (@Tropic.Mag.weak qq9 qq16 _ qq46 qq2 _ (Tropic.spot_intro qq9 qq16 16 qq2 29 rfl rfl) _ _
     (@Tropic.spot_intro qq9 qq16 15 _ 29 rfl rfl) (Tropic.Step.cost_lb qq9 qq2) qq55 (Tropic.Mag.twoMark qq9 (Q 509999999))) :); have qq62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq9 qq16 1 qq15 29 rfl rfl) _ _
     (Tropic.spot_intro qq9 qq16 16 qq2 29 rfl rfl) qq51 qq35 _ (Tropic.Mag.plus _ _ _ _ qq61 _ qq60) (@Tropic.checked qq9 qq16 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ qq62 :)
   have qq64 := Tropic.Mag.twoMark qq9 (Scale.v (SlackS 600000000))
   have qq65 := Tropic.Mag.weak _ _ _ qq46 _ _ (@Tropic.spot_intro qq9 qq16 15 _ 29 rfl rfl) _ _ (Tropic.spot_intro qq9 qq16 16 qq2 29 rfl rfl) (Tropic.Step.cost_ub _ _ qq63) qq56 qq64
   have qq66 := Tropic.Mag.rootMark qq9 (Scale.v (SlackS 600000000))
   have qq67 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq9 qq16 16 qq2 29 rfl rfl) _ _ (Tropic.spot_intro qq9 qq16 1 qq15 29 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) qq55 qq66
   have qq68 := Tropic.Mag.plus _ _ _ _ qq49 _ (Tropic.Mag.plus _ _ _ _ qq65 _ qq67)
   have qq69 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq9 qq16 15 _ 29 rfl rfl) _ qq68 (@Tropic.checked qq9 qq16 _ 29 rfl rfl)
   have qq75 := Tropic.checked qq9 qq16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 2)) 1))) 29 rfl rfl
   have qq83 := Tropic.Lin.ofGood _ _ true qq13 false _ _ (@Tropic.spot_intro qq9 qq16 11 _ 29 rfl rfl) (@Tropic.Op.maxX qq9 _ qq12)
   have qq86 := Tropic.Lin.ofGood _ _ true qq13 false _ _ (@Tropic.spot_intro qq9 qq16 14 _ 29 rfl rfl) (@Tropic.Op.maxX qq9 _ qq12)
   have qq101 := Tropic.spot_intro qq9 qq16 0 (max (qq14 - qq6) 0) 29 rfl rfl
   have qq102 := @Iff.mp _ (¬Tropic.Cmp qq9 qq2 qq15 (max (qq14 - qq6) 0)) (@Iff.refl _) H
   have qq103 := Tropic.checked qq9 qq16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))))) 29 rfl rfl
   have qq105 := fun (qq1 : ¬AlmostLE qq2 qq5 qq6) => have qq33 := (fun (qq32 : ¬Tropic.Cmp qq9 qq2 qq15 qq11) => qq1 (@Iff.mpr _ _ (@Iff.refl _) qq32) :); have qq36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq33) qq35 :);
     have qq38 := (fun (qq27 : ¬Tropic.Good qq9 false false (Tropic.Op.sub qq9 qq11 qq10)) => have qq29 := (Tropic.Lin.ofGood _ _ false qq11 false _ _ (Tropic.spot_intro qq9 qq16 3 qq13 29 rfl rfl) (Tropic.Op.maxComp qq9 qq10 qq12 qq27) :);
     have qq30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) qq28 (Tropic.Pack.spot (Nat.pow 29 3)) qq29 :); have qq31 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq9 qq16 _ qq11 _
     (Tropic.Lin.rzNeg _ _ _ qq19)) _ qq30 :); (Tropic.Lin.finish qq9 qq16 false qq11 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro qq9 qq16 2 qq11 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot
     (Nat.pow 29 3)))) qq31 0 (@Tropic.checked qq9 qq16 _ 29 rfl rfl) qq36 :) :); have qq39 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction qq38) :); have qq40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) qq26
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ qq17 qq39) :); have qq41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true qq13 _ qq24) _ qq40 :); have qq45 := (fun
     (qq43 : Tropic.Good qq9 false false qq13) => Tropic.Lin.finish qq9 qq16 false qq11 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro qq9 qq16 2 qq11 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 3))))
     (@Tropic.Lin.plus qq9 qq16 _ qq11 _ (@Tropic.Lin.ofZero qq9 qq16 _ qq11 _ (Tropic.Lin.rzNeg _ _ _ qq19)) _ (@Tropic.Lin.plus qq9 qq16 _ qq11 _ qq28 _ (@Tropic.Lin.ofGood qq9 qq16 _ qq11 _ qq13 _
     (Tropic.spot_intro qq9 qq16 3 qq13 29 rfl rfl) qq43))) 0 (@Tropic.checked qq9 qq16 _ 29 rfl rfl) qq36 :); have qq70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq9 qq16 1 qq15 29 rfl rfl) _ _
     (Tropic.spot_intro qq9 qq16 2 qq11 29 rfl rfl) (Classical.byContradiction qq33) qq35 qq69 :); have qq77 := (fun (qq71 : ¬Tropic.Cmp qq9 qq46 qq11 qq13) => have qq72 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro qq9 qq16 3 qq13 29 rfl rfl) qq71 :); have qq73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) qq28 (Tropic.Pack.spot (Nat.pow 29 3)) qq72 :); have qq74 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero qq9 qq16 _ qq11 _ (Tropic.Lin.rzNeg _ _ _ qq19)) _ qq73 :); (Tropic.Lin.finish qq9 qq16 false qq11 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro qq9 qq16 2 qq11 29 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8))
     (Tropic.Pack.spot (Nat.pow 29 3)))) qq74 0 qq75 qq36 :) :); have qq78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq9 qq16 2 qq11 29 rfl rfl) _ _ (Tropic.spot_intro qq9 qq16 3 qq13 29 rfl rfl)
     (Classical.byContradiction qq77) qq36 qq64 :); have qq81 := (fun (qq42 : Tropic.Promo qq9 true qq13 (max (qq5 - qq14) 0)) => have qq47 := (Tropic.Step.cmp_link _ qq46 _ _ (@Tropic.Step.promo_cmp qq9 qq13 _ _ qq42) qq45 :);
     have qq79 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak qq9 qq16 _ qq46 qq13 _ (Tropic.spot_intro qq9 qq16 3 qq13 29 rfl rfl) _ _ (@Tropic.spot_intro qq9 qq16 12 _ 29 rfl rfl)
     (@Tropic.Step.promo_cmp qq9 qq13 _ _ qq42) qq45 qq64) _ qq78 :); have qq80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq9 qq16 12 _ 29 rfl rfl) _ _ (Tropic.spot_intro qq9 qq16 1 qq15 29 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) K) qq47 _ (Tropic.Mag.plus _ _ _ _ qq70 _ qq79) (@Tropic.checked qq9 qq16 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ qq80 :) :); have qq82 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro qq9 qq16 12 _ 29 rfl rfl) qq81 :); have qq84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) qq82 (Tropic.Pack.spot (Nat.pow 29 11)) qq83 :); have qq95 := (fun
     (qq89 : Tropic.Good qq9 true true qq13) => have qq90 := (Tropic.Step.sign_zero _ qq13 (Tropic.Op.maxY qq9 qq10 qq12) qq89 :); have qq91 := (Tropic.Lin.ofGood _ _ false qq11 false _ _
     (Tropic.spot_intro qq9 qq16 3 qq13 29 rfl rfl) qq90 :); have qq92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 8)) qq28 (Tropic.Pack.spot (Nat.pow 29 3)) qq91 :); have qq93 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero qq9 qq16 _ qq11 _ (Tropic.Lin.rzNeg _ _ _ qq19)) _ qq92 :); (Tropic.Lin.finish qq9 qq16 false qq11 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro qq9 qq16 2 qq11 29 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8))
     (Tropic.Pack.spot (Nat.pow 29 3)))) qq93 0 qq75 qq36 :) :); have qq97 := (fun (qq7 : ¬Tropic.Promo qq9 true qq13 (max (qq14 - qq6) 0)) => have qq85 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro qq9 qq16 0 _ 29 rfl rfl) qq7 :); have qq87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) qq85 (Tropic.Pack.spot (Nat.pow 29 14)) qq86 :);
     have qq88 := (Tropic.Lin.plus _ _ _ _ _ qq41 _ (Tropic.Lin.plus _ _ _ _ _ qq84 _ qq87) :); (Tropic.Lin.finish qq9 qq16 true qq13 true (Tropic.Pack.spot (Nat.pow 29 3)) (@Tropic.spot_intro qq9 _ 3 qq13 29 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9))
     (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))
     (Tropic.Pack.spot (Nat.pow 29 14))))) qq88 0 (@Tropic.checked qq9 qq16 _ 29 rfl rfl) qq95 :) :); have qq98 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq97) :); have qq99 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro qq9 qq16 1 qq15 29 rfl rfl) _ _ (Tropic.spot_intro qq9 qq16 2 qq11 29 rfl rfl) (Classical.byContradiction qq33) qq35 (Tropic.Mag.rootMark qq9 qq2) :); have qq100 := (Tropic.Mag.plus _ _ _ _ qq99 _
     (@Tropic.Mag.plus qq9 qq16 qq2 _ (@Tropic.Mag.weak qq9 qq16 qq2 qq46 qq13 _ (Tropic.spot_intro qq9 qq16 3 qq13 29 rfl rfl) _ _ (@Tropic.spot_intro qq9 qq16 0 _ 29 rfl rfl) qq98 qq45 (@Tropic.Mag.twoMark qq9 qq2)) _
     (@Tropic.Mag.weak qq9 qq16 qq2 qq46 qq11 _ (Tropic.spot_intro qq9 qq16 2 qq11 29 rfl rfl) qq13 _ (Tropic.spot_intro qq9 qq16 3 qq13 29 rfl rfl) (Classical.byContradiction qq77) qq36 (@Tropic.Mag.twoMark qq9 qq2))) :);
     have qq104 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq101 _ _ (Tropic.spot_intro qq9 qq16 1 qq15 29 rfl rfl) qq102 (Tropic.Step.cmp_link _ qq46 _ _ qq98 qq45) _ qq100 qq103 :); (Tropic.Mag.finish _ _ qq104 :)
   exact Classical.byContradiction qq105)

end Outcome

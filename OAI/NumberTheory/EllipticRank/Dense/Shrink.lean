-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Dense.Split
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {C : HX G κ} {s : Obs G}
variable {X Y Z : C.Obj} {I J : NSA.Obj.{0}} [G.Small I] [G.Small J]

namespace Dense

/-- Stores matrices for each depth `d` (restrict to words of length `d`). -/
abbrev Letter := List Bool → List Bool → ℤ

/-- Infinite rectangle of letters; we read only prefixes. -/
abbrev Sheet := ℕ → ℕ → Letter

/-- Extract a subletter. -/
def bit (A : Letter) (s t : Bool) : Letter := fun i j => A (s :: i) (t :: j)
def hbit (A : Hy Letter) (s t : Bool) : Hy Letter :=
  Transfer.Prog.read ((_ : PUnit.{1}) × Letter) (fun ρ => Letter) (fun ρ => bit (delta% ρ.2) s t) (Transfer.Prog.push PUnit.{1} (fun ρ => Letter) (fixed Letter) Transfer.Prog.empty A) (fixed Letter) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Letter) (q3 : Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Letter) (fixed Letter) _ A _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Letter) (fun ρ => bit ρ.2 s t) _ (fixed Letter) _ q4 (@Transfer.tr_std q1 Type Letter) :); (Transfer.doneBase q1 _ q5 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Letter) q6 :)
       exact Transfer.doneClose _ _ q8))

def parity (n : ℕ) : Bool := n % 2 == 1

/-- Peel a bit: replace each letter by its four subletters. -/
def unfoldBit (A : Sheet) : Sheet :=
  fun i j => bit (A (i/2) (j/2)) (parity i) (parity j)

/-- Compress a row and a column child. Row/column point sets taken consecutive
from 0. `z=0` samples infinity; otherwise `z-1`. -/
def packBit (m n t z : ℕ) (A B : Sheet) : Sheet :=
  let U : Sheet := fun i j =>
    (A m j - (i : ℤ) • A i j) + (t : ℤ) • (B i n - ((m + j : ℕ) : ℤ) • B i j)
  let V : Sheet := fun i j => A i j + (t : ℤ) • B i j
  if z = 0 then V else U + ((z-1 : ℕ) : ℤ) • V

def letter (A : Hy Sheet) (i j : ℕˢ) : Hy Letter := Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × Sheet) × ℕ) × ℕ) (fun ρ => Letter) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × Sheet) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × Sheet) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Sheet) (fixed Sheet) Transfer.Prog.empty A) i) j) (fixed Letter) (by
                                                        (set_option backward.isDefEq.respectTransparency false in
                                                         have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Sheet) (q3 : Rep q1 A q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Sheet)
                                                           (fixed Sheet) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q14 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 i q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           ℕ) (fixed ℕ) _ i _ q4 q8 q5 :); have q12 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 j q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                           (fixed ℕ) _ j _ q6 q9 q7 :); have q11 := (Transfer.Prog.fits _ (fun ρ => Letter) (fun ρ => ρ.1.1.2 ρ.1.2 ρ.2) _ (fixed Letter) _ q10 (@Transfer.tr_std q1 Type Letter) :);
                                                           (Transfer.doneBase q1 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q12 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                           (@Transfer.tr_std q1 Type ℕ) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Sheet) q16 :)
                                                         exact Transfer.doneClose _ _ q18))
def expandSheet (A : Hy Sheet) : Hy Sheet := Transfer.Prog.read ((_ : PUnit.{1}) × Sheet) (fun ρ => Sheet) (fun ρ => unfoldBit (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Sheet) (fixed Sheet) Transfer.Prog.empty A) (fixed Sheet)
  (by
                                                 (set_option backward.isDefEq.respectTransparency false in
                                                  have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Sheet) (q3 : Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Sheet)
                                                    (fixed Sheet) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => Sheet) (fun ρ => unfoldBit ρ.2) _ (fixed Sheet) _ q4
                                                    (@Transfer.tr_std q1 Type Sheet) :); (Transfer.doneBase q1 _ q5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Sheet) q6 :)
                                                  exact Transfer.doneClose _ _ q8))
def shrinkSheet (m n t z : ℕˢ) (A B : Hy Sheet) : Hy Sheet :=
  Transfer.Prog.read ((_ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × Sheet) × Sheet) (fun ρ => Sheet) (fun ρ => packBit (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
    ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) × Sheet) (fun ρ => Sheet) (fixed Sheet) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) × ℕ) (fun ρ => Sheet) (fixed Sheet) (Transfer.Prog.push
    ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m) n) t) z) A) B) (fixed Sheet) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 m q2) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q29 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 q14 q5 :); have q27 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 t q6) =>
         have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ t _ q6 q15 q7 :); have q25 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 z q8) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ z _ q8 q16 q9 :); have q23 := (fun (q10 : ShelfModel.Sample → Sheet) (q11 : Rep q1 A q10) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Sheet) (fixed Sheet) _ A _ q10 q17 q11 :); have q21 := (fun
         (q12 : ShelfModel.Sample → Sheet) (q13 : Rep q1 B q12) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Sheet) (fixed Sheet) _ B _ q12 q18 q13 :); have q20 := (Transfer.Prog.fits _ (fun ρ => Sheet) (fun ρ =>
         packBit ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ (fixed Sheet) _ q19 (@Transfer.tr_std q1 Type Sheet) :); (Transfer.doneBase q1 _ q20 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type Sheet) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Sheet) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q25 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q31 :)
       exact Transfer.doneClose _ _ q33))

def scaleLetter (t : ℤˢ) (a : Hy Letter) : Hy Letter := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℤ) × Letter) (fun ρ => Letter) (fun ρ => (delta% (delta% ρ.1).2) • (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => Letter)
  (fixed Letter) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty t) a) (fixed Letter) (by
                                                            (set_option backward.isDefEq.respectTransparency false in
                                                             have q13 := fun (q1 : ShelfModel.Stage) => have q11 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 t q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                                               (fixed ℤ) _ t _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (fun (q4 : ShelfModel.Sample → Letter) (q5 : Rep q1 a q4) => have q7 := (Transfer.Prog.models_push _
                                                               (fun ρ => Letter) (fixed Letter) _ a _ q4 q6 q5 :); have q8 := (Transfer.Prog.fits _ (fun ρ => Letter) (fun ρ => ρ.1.2 • ρ.2) _ (fixed Letter) _ q7
                                                               (@Transfer.tr_std q1 Type Letter) :); (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Letter) q9 :) :);
                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q11 :)
                                                             exact Transfer.doneClose _ _ q13))

/-- Map reading letters as arrows at each depth. -/
structure Runner (X Y : C.Obj) where
  read : ℕˢ → Hy Letter → X ⟶ₕ Y
  legal : Legal read

namespace Runner
variable (R : Runner X Y)

/-- Reading laws including twofold recovery from the four subletters. -/
structure Rules (k : ℕˢ) : Prop where
  zero (A) : R.read 0 A = 0
  add {d} (hd : d ≤ k) (A B) : R.read d (A + B) = R.read d A + R.read d B
  scale {d} (hd : d ≤ k) (t : G.Integer) (A) :
    R.read d (scaleLetter t A) = t • R.read d A
  recovery {d} (hd : d < k) :
    ∃ (inlet : Bool → Bool → (X ⟶ₕ X)) (outlet : Bool → Bool → (Y ⟶ₕ Y)), ∀ (a b : Bool) (A : Hy Letter),
      twin (fun s t => R.read d (hbit A s t)) (inlet b) (outlet a) =
        if a = b then R.read (d+1) A else 0

/-- Read the `m`-by-`n` prefix as a matrix. -/
def block (d m n : ℕˢ) [G.Small (HFin m)] [G.Small (HFin n)] (A : Hy Sheet) :
    X.pow (HFin n) ⟶ₕ Y.pow (HFin m) :=
  Hom.matrix fun i j => R.read d (letter A (hval i) (hval j))

lemma legal_block : Legal R.block := by unfold block; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun fun J_5 r_4 x_5 a =>
                                          Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_matrix J_5) (Transfer.Prog.plot_readType ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2)
                                          (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_5) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
                                          (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (Transfer.Prog.plot_readType ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2)
                                          (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_5) (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app
                                          (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))))) (plot_proof fun i => x_4 (ieval r_4 i))) (plot_proof fun i => x_3
                                          (ieval r_3 (ieval r_4 i)))) (plot_fun fun J r x a => legal_auto X J)) (plot_fun fun J r x a => legal_auto Y J)) (plot_fun fun J_6 r_5 x_6 a => plot_fun fun J_7 r_6 x_7 a => Plot.app (Plot.app
  (R.legal J_7) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app
  (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Transfer.Prog.plot_read ((_ : (_ : (_ : PUnit.{1}) × Sheet) × ℕ) × ℕ) (fun ρ => Letter) (fun ρ =>
  ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Sheet) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Sheet) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Sheet)
  (legal_auto Transfer.Prog.empty J_7) (Plot.app (Plot.asLegal ‹Plot x_5› J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2)
  (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_7) (Plot.app (Plot.asLegal ‹Plot x_1› J_7) (Plot.app
  (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7)
  (plot_id J_7))))))))) (Plot.app (Plot.asLegal ‹Plot x_6› J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_7) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app
  (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))) ‹Plot x_7›)))))

variable {R} {k d m n : ℕˢ}

@[simp] lemma block_entry [G.Small (HFin m)] [G.Small (HFin n)] (A : Hy Sheet) (i j) :
    (R.block d m n A).entry i j = R.read d (letter A (hval i) (hval j)) :=
  Hom.entry_matrix (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J) (hB := by exact fun I => plot_fun fun J r x a => legal_auto Y J)
    (hm := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (R.legal J_1) (legal_auto d J_1)) (Transfer.Prog.plot_read ((_ : (_ : (_ : PUnit.{1}) × Sheet) × ℕ) × ℕ) (fun ρ => Letter) (fun ρ =>
    ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Sheet) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Sheet) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Sheet)
    (fixed Sheet) Transfer.Prog.empty A) J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty m) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2)
    (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J_1) ‹Plot x_1›))))) ..

/-- Rank of reading of the rectangular prefix. -/
def score (R : Runner X Y) (d m n : ℕˢ) (hm : G.Mod m) (hn : G.Mod n)
    (A : Hy Sheet) : G.R :=
  have := Scale.small_hFin hm
  have := Scale.small_hFin hn
  (R.block d m n A).rank

lemma legal_score : Legal R.score := by unfold score; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun fun J_5 r_4 x_5 a =>
                                          Plot.app (Plot.app (Plot.app (Hom.legal_rank J_5) (Plot.app (Plot.app (Plot.app (legal_pow J_5) (legal_auto X J_5)) (Transfer.Prog.plot_readType ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2)
                                          (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_5) (Plot.app (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app
                                          (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (plot_proof fun i => Scale.small_hFin (x_4 (ieval r_4 i))))) (Plot.app (Plot.app (Plot.app (legal_pow J_5)
                                          (legal_auto Y J_5)) (Transfer.Prog.plot_readType ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_5) (Plot.app
                                          (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5)
                                          (plot_id J_5))))))))) (plot_proof fun i => Scale.small_hFin (x_3 (ieval r_3 (ieval r_4 i)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_block R J_5) (Plot.app
  (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))))
  (Plot.app (Plot.asLegal ‹Plot x_1› J_5) (Plot.app (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5))))))) (Plot.app
  (Plot.asLegal ‹Plot x_2› J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))) (plot_proof fun i => Scale.small_hFin (x_3 (ieval r_3 (ieval r_4 i)))))
  (plot_proof fun i => Scale.small_hFin (x_4 (ieval r_4 i)))) ‹Plot x_5›)

lemma nonneg (hm : G.Mod m) (hn : G.Mod n) (A : Hy Sheet) :
    0 ≤ R.score d m n hm hn A := Hom.rank_nonneg _

lemma score_zero (h : R.Rules k) (hm : G.Mod m) (hn : G.Mod n) (A : Hy Sheet) :
    R.score 0 m n hm hn A = 0 := by
  have := Scale.small_hFin hm
  have := Scale.small_hFin hn
  unfold score
  have hz : R.block 0 m n A = 0 := Hom.entry_ext (hA := by exact fun I => plot_fun fun J r x a => legal_auto X J) (fun i j => by simp [h.zero])
  dsimp only
  rw [hz,Hom.rank,Sub.dim_eq_zero]
  ext; simp [Hom.mem_range]; exact eq_comm

set_option maxHeartbeats 4000000 in
/-- Peeling a bit and doubling the prefix dimensions at least doubles score. -/
lemma score_double
    (h : R.Rules k) (hd : d < k) (hm : G.Mod m) (hn : G.Mod n)
    {m' n' : ℕˢ} (hm' : G.Mod m') (hn' : G.Mod n') (me : 2*m ≤ m') (ne : 2*n ≤ n')
    (A : Hy Sheet) :
    2 * R.score (d+1) m n hm hn A ≤ R.score d m' n' hm' hn' (expandSheet A) := by

  have := Scale.small_hFin hm
  have := Scale.small_hFin hn
  have := Scale.small_hFin hm'
  have := Scale.small_hFin hn'
  obtain ⟨inlet,outlet,recov⟩ := h.recovery hd
  have pair (a b : ℕˢ) (hab : 2*a ≤ b) (s : Bool) :
      ∃ r : HFin a ⟶ᵢ HFin b, ∀ i, hval (r i) = 2*hval i + (std (Bool.toNat s)) := by
    cases s <;> (first
                 | (suffices q0 : ∀ (a b : ℕ), Nat.cast (nat_lit 2) * a ≤ b → ∃ (r : Fin a → Fin b), ∀ (i : Fin a), (r i).val = Nat.cast (nat_lit 2) * i.val + Bool.toNat false from (by
                       set_option backward.isDefEq.respectTransparency false in
                       have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       have q59 := fun (q1 : ShelfModel.Stage) => have q57 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 a q2) => have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 a) _
                         (@Transfer.Prog.models_push q1 _ _ _ _ a _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q8 := (Transfer.Prog.models_push _
                         (fun ρ => ℕ) (fixed ℕ) _ (2 * a) _ (fun i => Nat.cast 2 * q2 i) (@Transfer.Prog.models_empty q1) q7 :); have q55 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 b q4) => have q9 := (Transfer.Prog.models_push _
                         (fun ρ => ℕ) (fixed ℕ) _ b _ q4 q8 q5 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9 :); have q54 := (fun (q11 : Reidx q1) (q12 : ∀ (i : ShelfModel.Sample), Nat.cast 2 * q2
                         (q11.run i) ≤ q4 (q11.run i)) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :);
                         have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin a) _ (fun i => Fin (q2 (q11.run i)))
                         (@Transfer.Prog.models_empty q11.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ (fun i => q4 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q5 q11) :);
                         have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin b) _ (fun i => Fin (q4 (q11.run i))) q15 q17 :);
                         have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q49 := (fun (q20 : NSA.Obj.El (Arr (HFin a) (HFin b))) (q21 : Reidx q11.stage) (q22 : (i : ShelfModel.Sample) → Fin (q2 (q11.run
                         (q21.run i))) → Fin (q4 (q11.run (q21.run i)))) (q23 : Rep q21.stage q20 q22) => have q47 := (fun (q24 : NSA.Obj.El (HFin a)) (q25 : Reidx q21.stage) (q26 : (i : ShelfModel.Sample) → Fin (q2 (q11.run (q21.run
                         (q25.run i))))) (q27 : Rep q25.stage q24 q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ (fun i => q4 (q11.run (q21.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx
                         (Rep.reidx (Rep.reidx q5 q11) q21) q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ (fun i => q2 (q11.run (q21.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx
                         (Rep.reidx (Rep.reidx q3 q11) q21) q25) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin a) _
                         (fun i => Fin (q2 (q11.run (q21.run (q25.run i))))) (@Transfer.Prog.models_empty q25.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin b) _ (fun i => Fin (q4
                         (q11.run (q21.run (q25.run i))))) q31 (@Transfer.Prog.rep_readType _ _ _ _ _ q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin a) (HFin b)) _ q20 _ (fun i => q22 (q25.run i)) q32
                         (@Rep.reidx _ _ _ q20 q22 q23 q25) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin a) _ q24 _ q26 q33 q27 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (HFin a)
                         (HFin b) q20 q24) _ q34 :); have q36 := (@Transfer.Prog.models_push q25.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin b) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty b)
                         (ieval q20 q24) (fun i => ⟨PUnit.unit, q4 (q11.run (q21.run (q25.run i)))⟩) (fun i => q22 (q25.run i) (q26 i)) q28 q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 b (ieval q20 q24)) _ q36 :);
                         have q38 := (@instAddHy._proof_1 ℕ instAddNat (2 * hval q24) (std (Bool.toNat false)) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2)
                         (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std q25.stage ℕ (Nat.cast 2)) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin a) _ q24 _ q26 q29 q27 :);
                         have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 a q24) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q24) _ (fun i => (q26 i).val) q39 q41 :);
                         have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (hval q24)) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * hval q24) _ (fun i =>
                         Nat.cast 2 * (q26 i).val) (@Transfer.Prog.models_empty q25.stage) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std (Bool.toNat false)) _ (fun i => Bool.toNat false) q44
                         (@Transfer.tr_std q25.stage ℕ (Bool.toNat false)) :); (Transfer.tr_eq _ _ (hval (ieval q20 q24)) _ _ _ q37 (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q45) :) :); (@Transfer.tr_all q21.stage (HFin a) (fun i => Fin (q2
                         (q11.run (q21.run i)))) (fun i => hval (ieval q20 i) = 2 * hval i + std (Bool.toNat false)) (fun i i_1 => (q22 i i_1).val = Nat.cast 2 * i_1.val + Bool.toNat false) (@Transfer.Prog.rep_readType _ _ _ _ _
                         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ a _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ a _ (Rep.reidx q3 q11) q21))) q47 :) :); have q50 := (@Transfer.tr_ex q11.stage (Arr (HFin a) (HFin b))
                         (fun i => Fin (q2 (q11.run i)) → Fin (q4 (q11.run i))) (fun r => ∀ (i : NSA.Obj.El (HFin a)), hval (ieval r i) = 2 * hval i + std (Bool.toNat false)) (fun i r => ∀ (i_1 : Fin (q2
                         (q11.run i))), (r i_1).val = Nat.cast 2 * i_1.val + Bool.toNat false) q19 q49 :); have q52 := (fun (q51 : ShelfModel.Sample) => q0 _ _ (q12 q51) :); (Transfer.doneBase q11.stage _
                         (Transfer.finish _ _ q50 q52) :) :); (Transfer.dischargeProof _ _ _ hab _ q10 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q55 :) :);
                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q57 :)
                       exact Transfer.doneClose _ _ q59); clear a b hab; intro a b hab)
                 | (suffices q0 : ∀ (a b : ℕ), Nat.cast (nat_lit 2) * a ≤ b → ∃ (r : Fin a → Fin b), ∀ (i : Fin a), (r i).val = Nat.cast (nat_lit 2) * i.val + Bool.toNat true from (by
                       set_option backward.isDefEq.respectTransparency false in
                       have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       have q59 := fun (q1 : ShelfModel.Stage) => have q57 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 a q2) => have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 a) _
                         (@Transfer.Prog.models_push q1 _ _ _ _ a _ q2 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ _)) q3) :); have q8 := (Transfer.Prog.models_push _
                         (fun ρ => ℕ) (fixed ℕ) _ (2 * a) _ (fun i => Nat.cast 2 * q2 i) (@Transfer.Prog.models_empty q1) q7 :); have q55 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 b q4) => have q9 := (Transfer.Prog.models_push _
                         (fun ρ => ℕ) (fixed ℕ) _ b _ q4 q8 q5 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q9 :); have q54 := (fun (q11 : Reidx q1) (q12 : ∀ (i : ShelfModel.Sample), Nat.cast 2 * q2
                         (q11.run i) ≤ q4 (q11.run i)) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :);
                         have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin a) _ (fun i => Fin (q2 (q11.run i)))
                         (@Transfer.Prog.models_empty q11.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ (fun i => q4 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q5 q11) :);
                         have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin b) _ (fun i => Fin (q4 (q11.run i))) q15 q17 :);
                         have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :); have q49 := (fun (q20 : NSA.Obj.El (Arr (HFin a) (HFin b))) (q21 : Reidx q11.stage) (q22 : (i : ShelfModel.Sample) → Fin (q2 (q11.run
                         (q21.run i))) → Fin (q4 (q11.run (q21.run i)))) (q23 : Rep q21.stage q20 q22) => have q47 := (fun (q24 : NSA.Obj.El (HFin a)) (q25 : Reidx q21.stage) (q26 : (i : ShelfModel.Sample) → Fin (q2 (q11.run (q21.run
                         (q25.run i))))) (q27 : Rep q25.stage q24 q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ b _ (fun i => q4 (q11.run (q21.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx
                         (Rep.reidx (Rep.reidx q5 q11) q21) q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ (fun i => q2 (q11.run (q21.run (q25.run i)))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx
                         (Rep.reidx (Rep.reidx q3 q11) q21) q25) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin a) _
                         (fun i => Fin (q2 (q11.run (q21.run (q25.run i))))) (@Transfer.Prog.models_empty q25.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin b) _ (fun i => Fin (q4
                         (q11.run (q21.run (q25.run i))))) q31 (@Transfer.Prog.rep_readType _ _ _ _ _ q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin a) (HFin b)) _ q20 _ (fun i => q22 (q25.run i)) q32
                         (@Rep.reidx _ _ _ q20 q22 q23 q25) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin a) _ q24 _ q26 q33 q27 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (HFin a)
                         (HFin b) q20 q24) _ q34 :); have q36 := (@Transfer.Prog.models_push q25.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin b) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty b)
                         (ieval q20 q24) (fun i => ⟨PUnit.unit, q4 (q11.run (q21.run (q25.run i)))⟩) (fun i => q22 (q25.run i) (q26 i)) q28 q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 b (ieval q20 q24)) _ q36 :);
                         have q38 := (@instAddHy._proof_1 ℕ instAddNat (2 * hval q24) (std (Bool.toNat true)) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2)
                         (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std q25.stage ℕ (Nat.cast 2)) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin a) _ q24 _ q26 q29 q27 :);
                         have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 a q24) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q24) _ (fun i => (q26 i).val) q39 q41 :);
                         have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (hval q24)) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * hval q24) _ (fun i =>
                         Nat.cast 2 * (q26 i).val) (@Transfer.Prog.models_empty q25.stage) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std (Bool.toNat true)) _ (fun i => Bool.toNat true) q44
                         (@Transfer.tr_std q25.stage ℕ (Bool.toNat true)) :); (Transfer.tr_eq _ _ (hval (ieval q20 q24)) _ _ _ q37 (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q45) :) :); (@Transfer.tr_all q21.stage (HFin a) (fun i => Fin (q2
                         (q11.run (q21.run i)))) (fun i => hval (ieval q20 i) = 2 * hval i + std (Bool.toNat true)) (fun i i_1 => (q22 i i_1).val = Nat.cast 2 * i_1.val + Bool.toNat true) (@Transfer.Prog.rep_readType _ _ _ _ _
                         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ a _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ a _ (Rep.reidx q3 q11) q21))) q47 :) :); have q50 := (@Transfer.tr_ex q11.stage (Arr (HFin a) (HFin b))
                         (fun i => Fin (q2 (q11.run i)) → Fin (q4 (q11.run i))) (fun r => ∀ (i : NSA.Obj.El (HFin a)), hval (ieval r i) = 2 * hval i + std (Bool.toNat true)) (fun i r => ∀ (i_1 : Fin (q2
                         (q11.run i))), (r i_1).val = Nat.cast 2 * i_1.val + Bool.toNat true) q19 q49 :); have q52 := (fun (q51 : ShelfModel.Sample) => q0 _ _ (q12 q51) :); (Transfer.doneBase q11.stage _ (Transfer.finish _ _ q50 q52) :) :);
                         (Transfer.dischargeProof _ _ _ hab _ q10 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q57 :)
                       exact Transfer.doneClose _ _ q59); clear a b hab; intro a b hab)) <;> push_cast at hab
    · exact ⟨fun i => ⟨_,by simp; omega⟩,fun _ => rfl⟩
    · exact ⟨fun i => ⟨_,by simp; omega⟩,fun _ => rfl⟩
  choose r hr using pair m m' me
  choose c hc using pair n n' ne
  rw [two_mul]
  refine double_bit _ _ (fun s i => r s i) (fun s i => c s i)
    inlet outlet ?_ (by intro; (rename_i p4_1; exact fun I => plot_fun fun J r_1 x a => Plot.app (legal_ieval_const (r p4_1) J) ‹Plot x›))
      (by intro; (rename_i p4_1; exact fun I => plot_fun fun J r x a => Plot.app (legal_ieval_const (c p4_1) J) ‹Plot x›))
  intro a b i j
  have g (s t : Bool) :
      letter (expandSheet A) (hval (r s i)) (hval (c t j)) =
      hbit (letter A (hval i) (hval j)) s t := by
    rw [hr,hc]
    cases s <;> cases t <;> (first
                             | (suffices q0 : ∀ (A : Sheet) {m : ℕ} (i : Fin m) {n : ℕ} (j : Fin n), unfoldBit A (Nat.cast (nat_lit 2) * i.val + Bool.toNat false) (Nat.cast (nat_lit 2) * j.val + Bool.toNat false) = bit (A i.val j.val) false false from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   let q4 := fixed Sheet
                                   have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   let q25 := std (Bool.toNat false)
                                   let q26 := 2 * hval i + q25
                                   let q29 := 2 * hval j + q25
                                   let q33 := fixed Letter
                                   have q41 := fun (q19 : ShelfModel.Stage) => have q39 := (fun (q20 : ShelfModel.Sample → Sheet) (q21 : Rep q19 (expandSheet A) q20) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Sheet) q4 _
                                     (expandSheet A) _ q20 (@Transfer.Prog.models_empty q19) q21 :); have q37 := (fun (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q19 q26 q22) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                     (fixed ℕ) _ q26 _ q22 q30 q23 :); have q35 := (fun (q27 : ShelfModel.Sample → ℕ) (q28 : Rep q19 q29 q27) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q29 _ q27 q31 q28 :);
                                     have q34 := (Transfer.Prog.fits _ (fun ρ => Letter) (fun ρ => ρ.1.1.2 ρ.1.2 ρ.2) _ q33 _ q32 (@Transfer.tr_std q19 Type Letter) :); (Transfer.doneBase q19 _ q34 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                     (@Transfer.tr_std q19 Type ℕ) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type ℕ) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type Sheet) q39 :)
                                   have q49 := fun (q42 : ShelfModel.Stage) => have q47 := (fun (q43 : ShelfModel.Sample → Sheet) (q44 : Rep q42 A q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Sheet) q4 _ A _ q43
                                     (@Transfer.Prog.models_empty q42) q44 :); have q46 := (Transfer.Prog.fits _ (fun ρ => Sheet) (fun ρ => unfoldBit ρ.2) _ q4 _ q45 (@Transfer.tr_std q42 Type Sheet) :); (Transfer.doneBase q42 _ q46 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 Type Sheet) q47 :)
                                   have q53 := @instAddHy._proof_1 ℕ instAddNat (2 * hval i) q25
                                   have q63 := @instAddHy._proof_1 ℕ instAddNat (2 * hval j) q25
                                   let q76 := letter A (hval i) (hval j)
                                   have q81 := fun (q73 : ShelfModel.Stage) => have q79 := (fun (q74 : ShelfModel.Sample → Letter) (q75 : Rep q73 q76 q74) => have q77 := (Transfer.Prog.models_push _ (fun ρ => Letter) q33 _ q76 _ q74
                                     (@Transfer.Prog.models_empty q73) q75 :); have q78 := (Transfer.Prog.fits _ (fun ρ => Letter) (fun ρ => bit ρ.2 false false) _ q33 _ q77 (@Transfer.tr_std q73 Type Letter) :);
                                     (Transfer.doneBase q73 _ q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 Type Letter) q79 :)
                                   have q99 := fun (q82 : ShelfModel.Stage) => have q97 := (fun (q83 : ShelfModel.Sample → Sheet) (q84 : Rep q82 A q83) => have q89 := (Transfer.Prog.models_push _ (fun ρ => Sheet) q4 _ A _ q83
                                     (@Transfer.Prog.models_empty q82) q84 :); have q95 := (fun (q85 : ShelfModel.Sample → ℕ) (q86 : Rep q82 (hval i) q85) => have q90 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                     (hval i) _ q85 q89 q86 :); have q93 := (fun (q87 : ShelfModel.Sample → ℕ) (q88 : Rep q82 (hval j) q87) => have q91 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ q87 q90 q88 :);
                                     have q92 := (Transfer.Prog.fits _ (fun ρ => Letter) (fun ρ => ρ.1.1.2 ρ.1.2 ρ.2) _ q33 _ q91 (@Transfer.tr_std q82 Type Letter) :); (Transfer.doneBase q82 _ q92 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                     (@Transfer.tr_std q82 Type ℕ) q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q82 Type ℕ) q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q82 Type Sheet) q97 :)
                                   have q116 := fun (q1 : ShelfModel.Stage) => have q114 := (fun (q2 : ShelfModel.Sample → Sheet) (q3 : Rep q1 A q2) => have q112 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 m q5) =>
                                     have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q111 := (fun
                                     (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Fin (q5 (q9.run i))) (q11 : Rep q9.stage i q10) => have q109 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q9.stage n q12) =>
                                     have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q12 (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :);
                                     have q108 := (fun (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → Fin (q12 (q16.run i))) (q18 : Rep q16.stage j q17) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Sheet) q4 _ A _
                                     (fun i => q2 (q9.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q9) q16) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ q50 :);
                                     have q52 := (Transfer.Prog.models_push _ (fun ρ => Sheet) q4 _ (expandSheet A) _ (fun i => unfoldBit (q2 (q9.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) q51 :);
                                     have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std q16.stage ℕ (Nat.cast 2)) :);
                                     have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q5 (q9.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q6 q9) q16) :);
                                     have q56 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin m) _ i _ (fun i => q10 (q16.run i)) q55 (Rep.reidx q11 q16) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _
                                     (@hval._proof_1 m i) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q10 (q16.run i)).val) q54 q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _
                                     (@instMulHy._proof_1 ℕ instMulNat 2 (hval i)) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * hval i) _ (fun i => Nat.cast 2 * (q10 (q16.run i)).val)
                                     (@Transfer.Prog.models_empty q16.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _ (fun i => Bool.toNat false) q60 (@Transfer.tr_std q16.stage ℕ
                                     (Bool.toNat false)) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ (fun i => Nat.cast 2 * (q10 (q16.run i)).val + Bool.toNat false) q52
                                     (Transfer.Prog.rep_read _ _ _ _ _ q53 _ q61) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q12 (q16.run i)) (@Transfer.Prog.models_empty q16.stage)
                                     (Rep.reidx q13 q16) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ j _ q17 q64 q18 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n j) _ q65 :);
                                     have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q17 i).val) q54 q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2
                                     (hval j)) _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * hval j) _ (fun i => Nat.cast 2 * (q17 i).val) (@Transfer.Prog.models_empty q16.stage) q68 :);
                                     have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _ (fun i => Bool.toNat false) q69 (@Transfer.tr_std q16.stage ℕ (Bool.toNat false)) :); have q71 := (Transfer.Prog.models_push _
                                     (fun ρ => ℕ) (fixed ℕ) _ q29 _ (fun i => Nat.cast 2 * (q17 i).val + Bool.toNat false) q62 (Transfer.Prog.rep_read _ _ _ _ _ q63 _ q70) :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _
                                     (Transfer.doneClose _ _ q41) _ q71 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q99) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                                     (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q50 q57) q66) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Letter) q33 _ q76 _ (fun i => q2 (q9.run (q16.run i)) (q10 (q16.run i)).val (q17 i).val)
                                     (@Transfer.Prog.models_empty q16.stage) q100 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q81) _ q101 :); have q103 := (Transfer.tr_eq _ _ (letter (expandSheet A) q26 q29)
                                     (hbit q76 false false) _ _ q72 q102 :); have q106 := (fun (q104 : ShelfModel.Sample) => @q0 (q2 (q9.run (q16.run q104))) (q5 (q9.run (q16.run q104))) (q10 (q16.run q104)) (q12 (q16.run q104))
                                     (q17 q104) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q103 q106) :) :); (Transfer.discharge _ _ (HFin n) _ _ q15 q108 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                     (@Transfer.tr_std q9.stage Type ℕ) q109 :) :); (Transfer.discharge _ _ (HFin m) _ _ q8 q111 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q112 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Sheet) q114 :)
                                   exact Transfer.doneClose _ _ q116); rename_i qc2 qc1 _; clear m n score_double hm hn me ne A qc2 qc1 r hr c hc i j; intro A m i n j)
                             | (suffices q0 : ∀ (A : Sheet) {m : ℕ} (i : Fin m) {n : ℕ} (j : Fin n), unfoldBit A (Nat.cast (nat_lit 2) * i.val + Bool.toNat false) (Nat.cast (nat_lit 2) * j.val + Bool.toNat true) = bit (A i.val j.val) false true from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   let q4 := fixed Sheet
                                   have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   let q25 := 2 * hval i + std (Bool.toNat false)
                                   let q28 := 2 * hval j + std (Bool.toNat true)
                                   let q32 := fixed Letter
                                   have q40 := fun (q19 : ShelfModel.Stage) => have q38 := (fun (q20 : ShelfModel.Sample → Sheet) (q21 : Rep q19 (expandSheet A) q20) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Sheet) q4 _
                                     (expandSheet A) _ q20 (@Transfer.Prog.models_empty q19) q21 :); have q36 := (fun (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q19 q25 q22) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                     (fixed ℕ) _ q25 _ q22 q29 q23 :); have q34 := (fun (q26 : ShelfModel.Sample → ℕ) (q27 : Rep q19 q28 q26) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _ q26 q30 q27 :);
                                     have q33 := (Transfer.Prog.fits _ (fun ρ => Letter) (fun ρ => ρ.1.1.2 ρ.1.2 ρ.2) _ q32 _ q31 (@Transfer.tr_std q19 Type Letter) :); (Transfer.doneBase q19 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                     (@Transfer.tr_std q19 Type ℕ) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type ℕ) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type Sheet) q38 :)
                                   have q48 := fun (q41 : ShelfModel.Stage) => have q46 := (fun (q42 : ShelfModel.Sample → Sheet) (q43 : Rep q41 A q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Sheet) q4 _ A _ q42
                                     (@Transfer.Prog.models_empty q41) q43 :); have q45 := (Transfer.Prog.fits _ (fun ρ => Sheet) (fun ρ => unfoldBit ρ.2) _ q4 _ q44 (@Transfer.tr_std q41 Type Sheet) :); (Transfer.doneBase q41 _ q45 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 Type Sheet) q46 :)
                                   have q52 := @instAddHy._proof_1 ℕ instAddNat (2 * hval i) (std (Bool.toNat false))
                                   have q62 := @instAddHy._proof_1 ℕ instAddNat (2 * hval j) (std (Bool.toNat true))
                                   let q75 := letter A (hval i) (hval j)
                                   have q80 := fun (q72 : ShelfModel.Stage) => have q78 := (fun (q73 : ShelfModel.Sample → Letter) (q74 : Rep q72 q75 q73) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Letter) q32 _ q75 _ q73
                                     (@Transfer.Prog.models_empty q72) q74 :); have q77 := (Transfer.Prog.fits _ (fun ρ => Letter) (fun ρ => bit ρ.2 false true) _ q32 _ q76 (@Transfer.tr_std q72 Type Letter) :);
                                     (Transfer.doneBase q72 _ q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q72 Type Letter) q78 :)
                                   have q98 := fun (q81 : ShelfModel.Stage) => have q96 := (fun (q82 : ShelfModel.Sample → Sheet) (q83 : Rep q81 A q82) => have q88 := (Transfer.Prog.models_push _ (fun ρ => Sheet) q4 _ A _ q82
                                     (@Transfer.Prog.models_empty q81) q83 :); have q94 := (fun (q84 : ShelfModel.Sample → ℕ) (q85 : Rep q81 (hval i) q84) => have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                     (hval i) _ q84 q88 q85 :); have q92 := (fun (q86 : ShelfModel.Sample → ℕ) (q87 : Rep q81 (hval j) q86) => have q90 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ q86 q89 q87 :);
                                     have q91 := (Transfer.Prog.fits _ (fun ρ => Letter) (fun ρ => ρ.1.1.2 ρ.1.2 ρ.2) _ q32 _ q90 (@Transfer.tr_std q81 Type Letter) :); (Transfer.doneBase q81 _ q91 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                     (@Transfer.tr_std q81 Type ℕ) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81 Type ℕ) q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81 Type Sheet) q96 :)
                                   have q115 := fun (q1 : ShelfModel.Stage) => have q113 := (fun (q2 : ShelfModel.Sample → Sheet) (q3 : Rep q1 A q2) => have q111 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 m q5) =>
                                     have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q110 := (fun
                                     (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Fin (q5 (q9.run i))) (q11 : Rep q9.stage i q10) => have q108 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q9.stage n q12) =>
                                     have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q12 (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :);
                                     have q107 := (fun (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → Fin (q12 (q16.run i))) (q18 : Rep q16.stage j q17) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Sheet) q4 _ A _
                                     (fun i => q2 (q9.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q9) q16) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q48) _ q49 :);
                                     have q51 := (Transfer.Prog.models_push _ (fun ρ => Sheet) q4 _ (expandSheet A) _ (fun i => unfoldBit (q2 (q9.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) q50 :);
                                     have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std q16.stage ℕ (Nat.cast 2)) :);
                                     have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q5 (q9.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q6 q9) q16) :);
                                     have q55 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin m) _ i _ (fun i => q10 (q16.run i)) q54 (Rep.reidx q11 q16) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _
                                     (@hval._proof_1 m i) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q10 (q16.run i)).val) q53 q56 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _
                                     (@instMulHy._proof_1 ℕ instMulNat 2 (hval i)) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * hval i) _ (fun i => Nat.cast 2 * (q10 (q16.run i)).val)
                                     (@Transfer.Prog.models_empty q16.stage) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std (Bool.toNat false)) _ (fun i => Bool.toNat false) q59 (@Transfer.tr_std q16.stage ℕ
                                     (Bool.toNat false)) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _ (fun i => Nat.cast 2 * (q10 (q16.run i)).val + Bool.toNat false) q51
                                     (Transfer.Prog.rep_read _ _ _ _ _ q52 _ q60) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q12 (q16.run i)) (@Transfer.Prog.models_empty q16.stage)
                                     (Rep.reidx q13 q16) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ j _ q17 q63 q18 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n j) _ q64 :);
                                     have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q17 i).val) q53 q65 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2
                                     (hval j)) _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * hval j) _ (fun i => Nat.cast 2 * (q17 i).val) (@Transfer.Prog.models_empty q16.stage) q67 :);
                                     have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std (Bool.toNat true)) _ (fun i => Bool.toNat true) q68 (@Transfer.tr_std q16.stage ℕ (Bool.toNat true)) :);
                                     have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _ (fun i => Nat.cast 2 * (q17 i).val + Bool.toNat true) q61 (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q69) :);
                                     have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q40) _ q70 :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q98) _
                                     (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q49 q56) q65) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Letter) q32 _ q75 _ (fun i => q2 (q9.run
                                     (q16.run i)) (q10 (q16.run i)).val (q17 i).val) (@Transfer.Prog.models_empty q16.stage) q99 :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q80) _ q100 :);
                                     have q102 := (Transfer.tr_eq _ _ (letter (expandSheet A) q25 q28) (hbit q75 false true) _ _ q71 q101 :); have q105 := (fun (q103 : ShelfModel.Sample) => @q0 (q2 (q9.run (q16.run q103))) (q5 (q9.run
                                     (q16.run q103))) (q10 (q16.run q103)) (q12 (q16.run q103)) (q17 q103) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q102 q105) :) :); (Transfer.discharge _ _ (HFin n) _ _ q15 q107 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q108 :) :); (Transfer.discharge _ _ (HFin m) _ _ q8 q110 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                     (@Transfer.tr_std q1 Type ℕ) q111 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Sheet) q113 :)
                                   exact Transfer.doneClose _ _ q115); rename_i qc2 qc1 _; clear m n score_double hm hn me ne A qc2 qc1 r hr c hc i j; intro A m i n j)
                             | (suffices q0 : ∀ (A : Sheet) {m : ℕ} (i : Fin m) {n : ℕ} (j : Fin n), unfoldBit A (Nat.cast (nat_lit 2) * i.val + Bool.toNat true) (Nat.cast (nat_lit 2) * j.val + Bool.toNat false) = bit (A i.val j.val) true false from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   let q4 := fixed Sheet
                                   have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   let q25 := 2 * hval i + std (Bool.toNat true)
                                   let q28 := 2 * hval j + std (Bool.toNat false)
                                   let q32 := fixed Letter
                                   have q40 := fun (q19 : ShelfModel.Stage) => have q38 := (fun (q20 : ShelfModel.Sample → Sheet) (q21 : Rep q19 (expandSheet A) q20) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Sheet) q4 _
                                     (expandSheet A) _ q20 (@Transfer.Prog.models_empty q19) q21 :); have q36 := (fun (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q19 q25 q22) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                     (fixed ℕ) _ q25 _ q22 q29 q23 :); have q34 := (fun (q26 : ShelfModel.Sample → ℕ) (q27 : Rep q19 q28 q26) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _ q26 q30 q27 :);
                                     have q33 := (Transfer.Prog.fits _ (fun ρ => Letter) (fun ρ => ρ.1.1.2 ρ.1.2 ρ.2) _ q32 _ q31 (@Transfer.tr_std q19 Type Letter) :); (Transfer.doneBase q19 _ q33 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                     (@Transfer.tr_std q19 Type ℕ) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type ℕ) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type Sheet) q38 :)
                                   have q48 := fun (q41 : ShelfModel.Stage) => have q46 := (fun (q42 : ShelfModel.Sample → Sheet) (q43 : Rep q41 A q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Sheet) q4 _ A _ q42
                                     (@Transfer.Prog.models_empty q41) q43 :); have q45 := (Transfer.Prog.fits _ (fun ρ => Sheet) (fun ρ => unfoldBit ρ.2) _ q4 _ q44 (@Transfer.tr_std q41 Type Sheet) :); (Transfer.doneBase q41 _ q45 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 Type Sheet) q46 :)
                                   have q52 := @instAddHy._proof_1 ℕ instAddNat (2 * hval i) (std (Bool.toNat true))
                                   have q62 := @instAddHy._proof_1 ℕ instAddNat (2 * hval j) (std (Bool.toNat false))
                                   let q75 := letter A (hval i) (hval j)
                                   have q80 := fun (q72 : ShelfModel.Stage) => have q78 := (fun (q73 : ShelfModel.Sample → Letter) (q74 : Rep q72 q75 q73) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Letter) q32 _ q75 _ q73
                                     (@Transfer.Prog.models_empty q72) q74 :); have q77 := (Transfer.Prog.fits _ (fun ρ => Letter) (fun ρ => bit ρ.2 true false) _ q32 _ q76 (@Transfer.tr_std q72 Type Letter) :);
                                     (Transfer.doneBase q72 _ q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q72 Type Letter) q78 :)
                                   have q98 := fun (q81 : ShelfModel.Stage) => have q96 := (fun (q82 : ShelfModel.Sample → Sheet) (q83 : Rep q81 A q82) => have q88 := (Transfer.Prog.models_push _ (fun ρ => Sheet) q4 _ A _ q82
                                     (@Transfer.Prog.models_empty q81) q83 :); have q94 := (fun (q84 : ShelfModel.Sample → ℕ) (q85 : Rep q81 (hval i) q84) => have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                     (hval i) _ q84 q88 q85 :); have q92 := (fun (q86 : ShelfModel.Sample → ℕ) (q87 : Rep q81 (hval j) q86) => have q90 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ q86 q89 q87 :);
                                     have q91 := (Transfer.Prog.fits _ (fun ρ => Letter) (fun ρ => ρ.1.1.2 ρ.1.2 ρ.2) _ q32 _ q90 (@Transfer.tr_std q81 Type Letter) :); (Transfer.doneBase q81 _ q91 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                     (@Transfer.tr_std q81 Type ℕ) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81 Type ℕ) q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81 Type Sheet) q96 :)
                                   have q115 := fun (q1 : ShelfModel.Stage) => have q113 := (fun (q2 : ShelfModel.Sample → Sheet) (q3 : Rep q1 A q2) => have q111 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 m q5) =>
                                     have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q110 := (fun
                                     (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Fin (q5 (q9.run i))) (q11 : Rep q9.stage i q10) => have q108 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q9.stage n q12) =>
                                     have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q12 (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :);
                                     have q107 := (fun (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → Fin (q12 (q16.run i))) (q18 : Rep q16.stage j q17) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Sheet) q4 _ A _
                                     (fun i => q2 (q9.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q9) q16) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q48) _ q49 :);
                                     have q51 := (Transfer.Prog.models_push _ (fun ρ => Sheet) q4 _ (expandSheet A) _ (fun i => unfoldBit (q2 (q9.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) q50 :);
                                     have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std q16.stage ℕ (Nat.cast 2)) :);
                                     have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q5 (q9.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q6 q9) q16) :);
                                     have q55 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin m) _ i _ (fun i => q10 (q16.run i)) q54 (Rep.reidx q11 q16) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _
                                     (@hval._proof_1 m i) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q10 (q16.run i)).val) q53 q56 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _
                                     (@instMulHy._proof_1 ℕ instMulNat 2 (hval i)) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * hval i) _ (fun i => Nat.cast 2 * (q10 (q16.run i)).val)
                                     (@Transfer.Prog.models_empty q16.stage) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std (Bool.toNat true)) _ (fun i => Bool.toNat true) q59 (@Transfer.tr_std q16.stage ℕ
                                     (Bool.toNat true)) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _ (fun i => Nat.cast 2 * (q10 (q16.run i)).val + Bool.toNat true) q51
                                     (Transfer.Prog.rep_read _ _ _ _ _ q52 _ q60) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q12 (q16.run i)) (@Transfer.Prog.models_empty q16.stage)
                                     (Rep.reidx q13 q16) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ j _ q17 q63 q18 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n j) _ q64 :);
                                     have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q17 i).val) q53 q65 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2
                                     (hval j)) _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * hval j) _ (fun i => Nat.cast 2 * (q17 i).val) (@Transfer.Prog.models_empty q16.stage) q67 :);
                                     have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std (Bool.toNat false)) _ (fun i => Bool.toNat false) q68 (@Transfer.tr_std q16.stage ℕ (Bool.toNat false)) :);
                                     have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _ (fun i => Nat.cast 2 * (q17 i).val + Bool.toNat false) q61 (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q69) :);
                                     have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q40) _ q70 :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q98) _
                                     (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q49 q56) q65) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Letter) q32 _ q75 _ (fun i => q2 (q9.run
                                     (q16.run i)) (q10 (q16.run i)).val (q17 i).val) (@Transfer.Prog.models_empty q16.stage) q99 :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q80) _ q100 :);
                                     have q102 := (Transfer.tr_eq _ _ (letter (expandSheet A) q25 q28) (hbit q75 true false) _ _ q71 q101 :); have q105 := (fun (q103 : ShelfModel.Sample) => @q0 (q2 (q9.run (q16.run q103))) (q5 (q9.run
                                     (q16.run q103))) (q10 (q16.run q103)) (q12 (q16.run q103)) (q17 q103) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q102 q105) :) :); (Transfer.discharge _ _ (HFin n) _ _ q15 q107 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q108 :) :); (Transfer.discharge _ _ (HFin m) _ _ q8 q110 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                     (@Transfer.tr_std q1 Type ℕ) q111 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Sheet) q113 :)
                                   exact Transfer.doneClose _ _ q115); rename_i qc2 qc1 _; clear m n score_double hm hn me ne A qc2 qc1 r hr c hc i j; intro A m i n j)
                             | (suffices q0 : ∀ (A : Sheet) {m : ℕ} (i : Fin m) {n : ℕ} (j : Fin n), unfoldBit A (Nat.cast (nat_lit 2) * i.val + Bool.toNat true) (Nat.cast (nat_lit 2) * j.val + Bool.toNat true) = bit (A i.val j.val) true true from (by
                                   set_option backward.isDefEq.respectTransparency false in
                                   let q4 := fixed Sheet
                                   have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   let q25 := std (Bool.toNat true)
                                   let q26 := 2 * hval i + q25
                                   let q29 := 2 * hval j + q25
                                   let q33 := fixed Letter
                                   have q41 := fun (q19 : ShelfModel.Stage) => have q39 := (fun (q20 : ShelfModel.Sample → Sheet) (q21 : Rep q19 (expandSheet A) q20) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Sheet) q4 _
                                     (expandSheet A) _ q20 (@Transfer.Prog.models_empty q19) q21 :); have q37 := (fun (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q19 q26 q22) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                     (fixed ℕ) _ q26 _ q22 q30 q23 :); have q35 := (fun (q27 : ShelfModel.Sample → ℕ) (q28 : Rep q19 q29 q27) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q29 _ q27 q31 q28 :);
                                     have q34 := (Transfer.Prog.fits _ (fun ρ => Letter) (fun ρ => ρ.1.1.2 ρ.1.2 ρ.2) _ q33 _ q32 (@Transfer.tr_std q19 Type Letter) :); (Transfer.doneBase q19 _ q34 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                     (@Transfer.tr_std q19 Type ℕ) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type ℕ) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type Sheet) q39 :)
                                   have q49 := fun (q42 : ShelfModel.Stage) => have q47 := (fun (q43 : ShelfModel.Sample → Sheet) (q44 : Rep q42 A q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Sheet) q4 _ A _ q43
                                     (@Transfer.Prog.models_empty q42) q44 :); have q46 := (Transfer.Prog.fits _ (fun ρ => Sheet) (fun ρ => unfoldBit ρ.2) _ q4 _ q45 (@Transfer.tr_std q42 Type Sheet) :); (Transfer.doneBase q42 _ q46 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 Type Sheet) q47 :)
                                   have q53 := @instAddHy._proof_1 ℕ instAddNat (2 * hval i) q25
                                   have q63 := @instAddHy._proof_1 ℕ instAddNat (2 * hval j) q25
                                   let q76 := letter A (hval i) (hval j)
                                   have q81 := fun (q73 : ShelfModel.Stage) => have q79 := (fun (q74 : ShelfModel.Sample → Letter) (q75 : Rep q73 q76 q74) => have q77 := (Transfer.Prog.models_push _ (fun ρ => Letter) q33 _ q76 _ q74
                                     (@Transfer.Prog.models_empty q73) q75 :); have q78 := (Transfer.Prog.fits _ (fun ρ => Letter) (fun ρ => bit ρ.2 true true) _ q33 _ q77 (@Transfer.tr_std q73 Type Letter) :);
                                     (Transfer.doneBase q73 _ q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 Type Letter) q79 :)
                                   have q99 := fun (q82 : ShelfModel.Stage) => have q97 := (fun (q83 : ShelfModel.Sample → Sheet) (q84 : Rep q82 A q83) => have q89 := (Transfer.Prog.models_push _ (fun ρ => Sheet) q4 _ A _ q83
                                     (@Transfer.Prog.models_empty q82) q84 :); have q95 := (fun (q85 : ShelfModel.Sample → ℕ) (q86 : Rep q82 (hval i) q85) => have q90 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                     (hval i) _ q85 q89 q86 :); have q93 := (fun (q87 : ShelfModel.Sample → ℕ) (q88 : Rep q82 (hval j) q87) => have q91 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ q87 q90 q88 :);
                                     have q92 := (Transfer.Prog.fits _ (fun ρ => Letter) (fun ρ => ρ.1.1.2 ρ.1.2 ρ.2) _ q33 _ q91 (@Transfer.tr_std q82 Type Letter) :); (Transfer.doneBase q82 _ q92 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                     (@Transfer.tr_std q82 Type ℕ) q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q82 Type ℕ) q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q82 Type Sheet) q97 :)
                                   have q116 := fun (q1 : ShelfModel.Stage) => have q114 := (fun (q2 : ShelfModel.Sample → Sheet) (q3 : Rep q1 A q2) => have q112 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 m q5) =>
                                     have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q111 := (fun
                                     (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Fin (q5 (q9.run i))) (q11 : Rep q9.stage i q10) => have q109 := (fun (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q9.stage n q12) =>
                                     have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q12 (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q14 :);
                                     have q108 := (fun (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → Fin (q12 (q16.run i))) (q18 : Rep q16.stage j q17) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Sheet) q4 _ A _
                                     (fun i => q2 (q9.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q9) q16) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q49) _ q50 :);
                                     have q52 := (Transfer.Prog.models_push _ (fun ρ => Sheet) q4 _ (expandSheet A) _ (fun i => unfoldBit (q2 (q9.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) q51 :);
                                     have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std q16.stage ℕ (Nat.cast 2)) :);
                                     have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ m _ (fun i => q5 (q9.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q6 q9) q16) :);
                                     have q56 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin m) _ i _ (fun i => q10 (q16.run i)) q55 (Rep.reidx q11 q16) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _
                                     (@hval._proof_1 m i) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q10 (q16.run i)).val) q54 q57 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _
                                     (@instMulHy._proof_1 ℕ instMulNat 2 (hval i)) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (2 * hval i) _ (fun i => Nat.cast 2 * (q10 (q16.run i)).val)
                                     (@Transfer.Prog.models_empty q16.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _ (fun i => Bool.toNat true) q60 (@Transfer.tr_std q16.stage ℕ (Bool.toNat true)) :);
                                     have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q26 _ (fun i => Nat.cast 2 * (q10 (q16.run i)).val + Bool.toNat true) q52 (Transfer.Prog.rep_read _ _ _ _ _ q53 _ q61) :);
                                     have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q12 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q13 q16) :); have q65 := (Transfer.Prog.models_push _
                                     (fun ρ => Fin ρ.2) (HFin n) _ j _ q17 q64 q18 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n j) _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _
                                     (fun i => (q17 i).val) q54 q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat 2 (hval j)) _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                     (2 * hval j) _ (fun i => Nat.cast 2 * (q17 i).val) (@Transfer.Prog.models_empty q16.stage) q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _ (fun i => Bool.toNat true) q69
                                     (@Transfer.tr_std q16.stage ℕ (Bool.toNat true)) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q29 _ (fun i => Nat.cast 2 * (q17 i).val + Bool.toNat true) q62
                                     (Transfer.Prog.rep_read _ _ _ _ _ q63 _ q70) :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q41) _ q71 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _
                                     (Transfer.doneClose _ _ q99) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q50 q57) q66) :); have q101 := (Transfer.Prog.models_push _ (fun ρ =>
                                     Letter) q33 _ q76 _ (fun i => q2 (q9.run (q16.run i)) (q10 (q16.run i)).val (q17 i).val) (@Transfer.Prog.models_empty q16.stage) q100 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _
                                     (Transfer.doneClose _ _ q81) _ q101 :); have q103 := (Transfer.tr_eq _ _ (letter (expandSheet A) q26 q29) (hbit q76 true true) _ _ q72 q102 :); have q106 := (fun (q104 : ShelfModel.Sample) => @q0 (q2
                                     (q9.run (q16.run q104))) (q5 (q9.run (q16.run q104))) (q10 (q16.run q104)) (q12 (q16.run q104)) (q17 q104) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q103 q106) :) :);
                                     (Transfer.discharge _ _ (HFin n) _ _ q15 q108 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q109 :) :); (Transfer.discharge _ _ (HFin m) _ _ q8 q111 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q112 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Sheet) q114 :)
                                   exact Transfer.doneClose _ _ q116); rename_i qc2 qc1 _; clear m n score_double hm hn me ne A qc2 qc1 r hr c hc i j; intro A m i n j)) <;>
      simp [unfoldBit,parity,Nat.mul_add_div]
  simp_rw [block_entry, g]
  exact recov ..

end Runner
end Dense
end OAI.NumberTheory.RankCircuits.HX

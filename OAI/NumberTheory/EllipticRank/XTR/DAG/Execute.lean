-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Braid
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Form
public import OAI.NumberTheory.EllipticRank.XTR.DAG.Merge

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Vertical

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096
variable {G H D : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₂ : HX.Sig H} {E : HX H κ₂}
variable {V : E.Obj} {O : C.Obj} (v : Vertical D V O)

variable {N : ℤˢ} (cap : FitsZ G N)
variable {I P : NSA.Obj.{0}}

def fetch (n : ℤˢ) (w : I ×ᵢ ZSeg 0 N → V.Sector) (i : I) :=
  v.form cap n (fun j => w (ipair i j))

theorem legal_fetch : Legal (@fetch G H D κ C κ₂ E V O v) := by unfold fetch; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a =>
                                                                  plot_fun fun J_5 r_4 x_5 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_form v J_5) (Plot.app (Plot.asLegal ‹Plot x› J_5) (Plot.app (legal_ieval_const r J_5) (Plot.app
                                                                  (legal_ieval_const r_1 J_5) (Plot.app (legal_ieval_const r_2 J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app (legal_ieval_const r_4 J_5) (plot_id J_5)))))))) (plot_proof
                                                                  fun i => x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_5) (Plot.app (legal_ieval_const r_3 J_5) (Plot.app
                                                                  (legal_ieval_const r_4 J_5) (plot_id J_5))))) (plot_fun fun J_6 r_5 x_6 a => Plot.app (Plot.app (Plot.asLegal ‹Plot x_4› J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app
  (legal_ieval_const r_5 J_6) (plot_id J_6)))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push
  ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J_6) (Plot.app (Plot.asLegal ‹Plot x_2› J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app
  (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))) (Transfer.Prog.plot_readType ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ =>
  ℤ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app
  (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))))) (Plot.app (Plot.asLegal ‹Plot x_5› J_6) (Plot.app
  (legal_ieval_const r_5 J_6) (plot_id J_6)))) ‹Plot x_6›)))

theorem fetch_braid {n : P → ℤˢ} {r : P → I} {k : P → ℤˢ}
    (ln : Legal n) (lr : Legal r) (lk : Legal k) :
    Braid (fun p w => v.fetch cap (n p) w (r p) (k p)) := by
  have := (cap.mono v.fine).seg
  unfold fetch form gate
  apply Braid.join
  refine .ite (.const (by exact fun I => plot_fun fun J r x a => legal_auto v.north J)) (.ite ?_ (.const (by exact fun I => plot_fun fun J r x a => legal_auto v.south J))
    (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_and J) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ)
          (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Plot.app (lk J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1)
          (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty P) (ZSeg 0 N)) J) ‹Plot x›)))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
          ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) N) J)
          (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty P) (ZSeg 0 N)) J) ‹Plot x›)))))))
          (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J)
    (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto
    (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) N) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2)
    (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty P) (ZSeg 0 N)) J) ‹Plot x›))))) (Plot.app (ln J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ =>
    ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty P)
      (ZSeg 0 N)) J) ‹Plot x›))))))) (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Plot.app (lk J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty P) (ZSeg 0 N)) J) ‹Plot x›)))) (legal_auto 0 J)))
  exact .sup (.inf (.read (by exact fun I_1 => plot_fun fun J r_1 x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2))
                                (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (ZSeg 0 N)) J) (Plot.app (lr J) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty P) (ZSeg 0 N)) J) ‹Plot x›)))) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty P) (ZSeg 0 N)) J) ‹Plot x›))))) (.const
    (by exact fun I => plot_fun fun J r x a => legal_auto v.north J))) (.const (by exact fun I => plot_fun fun J r x a => legal_auto v.south J))

theorem execute [Testable I] {d len : ℕˢ} (h : V.IDC d) (ld : len ≤ d)
    (n : ℕˢ → ℤˢ) (ln : Legal n) (range : ∀ t, 0 ≤ n t ∧ n t ≤ N)
    {x : I → ℤˢ → V.Sector} (lx : Legal x) (rx : ∀ i, v.Ready (n 0) (x i))
    (f : ℕˢ → I → (I → ℤˢ → V.Sector) → ℤˢ → V.Sector)
    (prog : Braid (fun p w => f (ifst p) (ifst (isnd p)) (v.fetch cap (n (ifst p)) w)
      (ZSeg.val (a := 0) (b := N) (isnd (isnd p)))))
    (rf : ∀ t < len, ∀ i z, (∀ j, v.Ready (n t) (z j)) → v.Ready (n (t+1)) (f t i z)) :
    ∃ y : ℕˢ → I → ℤˢ → V.Sector, Legal y ∧ (∀ t i, v.Ready (n t) (y t i)) ∧
      y 0 = x ∧ ∀ t < len, ∀ i, y (t+1) i = f t i (y t) := by
  have := cap.seg
  have := Scale.Small.testable G (ZSeg 0 N)
  obtain ⟨w,lw,w0,s⟩ := h.braid (x := fun p : I ×ᵢ ZSeg 0 N => x (ifst p) (ZSeg.val (isnd p)))
    (by exact fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (lx J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty I) (ZSeg 0 N)) J) ‹Plot x_1›))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℤ) × ℤ) × ↥(Finset.Icc ρ.1.2 ρ.2)) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
      ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ↥(Finset.Icc ρ.1.2 ρ.2)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℤ) (fixed ℤ) Transfer.Prog.empty 0) N) J)
      (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
      ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (ZSeg 0 N)) J) ‹Plot x_1›))))) (fun t p a => f t (ifst p) (v.fetch cap
      (n t) a) (ZSeg.val (isnd p))) prog
  let y t := v.fetch cap (n t) (w t)
  have r t i : v.Ready (n t) (y t i) := v.ready_form cap (range t).1 (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (lw J) (legal_auto t J)) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) (ZSeg 0 N)) i) J) ‹Plot x›)))
  refine ⟨y,by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_fetch v J) (legal_auto N J)) (plot_proof fun i => cap)) (legal_auto I J)) (Plot.app (ln J) ‹Plot x›)) (Plot.app
                 (lw J) ‹Plot x›),r, ?_,fun t k i => ?_⟩
  · funext i
    simpa [y,fetch,w0] using (rx i).form_eq cap (range 0).1 (range 0).2
  · simpa [y,fetch,s t (k.trans_le ld)] using
      (rf t k i _ (r t)).form_eq cap (range _).1 (range _).2

end OAI.NumberTheory.RankCircuits.XTR.Vertical

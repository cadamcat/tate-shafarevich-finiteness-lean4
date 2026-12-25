-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Inv.Book
public import OAI.NumberTheory.EllipticRank.Inv.Quote.Mix

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}


variable {E : P.Extra} {B : P.Book} {p q : P.Table}
variable (m : Blend)

theorem Blanket.blend (l : P.Blanket p) (r : P.Blanket q) :
    P.Blanket (m.of p q) where
  mono c v _ _ _ _ h := by apply m.le (l.mono c v h) (r.mono c v h) <;> (first
                                                                         | (set_option backward.isDefEq.respectTransparency false in
                                                                            rename_i qqi1 _ qqi2 _
                                                                            let qq1 : (Query (Catalog.Sym (Catalog.tokens P.C)) P.K) := { c := c, v := v, s := qqi1, t := qqi2 }
                                                                            exact @id (Blend.Mix m (p qq1) (q qq1) (Blend.of m p q qq1)) (@Blend.val m (p qq1) (q qq1)))
                                                                         | (set_option backward.isDefEq.respectTransparency false in
                                                                            rename_i qqi1 _ qqi2
                                                                            let qq1 : (Query (Catalog.Sym (Catalog.tokens P.C)) P.K) := { c := c, v := v, s := qqi1, t := qqi2 }
                                                                            exact @id (Blend.Mix m (p qq1) (q qq1) (Blend.of m p q qq1)) (@Blend.val m (p qq1) (q qq1))))
  reindex e v s t := by apply m.eq (l.reindex e v s t) (r.reindex e v s t) <;> (first
                                                                                | (set_option backward.isDefEq.respectTransparency false in
                                                                                   rename_i qqi1 qqi2
                                                                                   let qq1 : (Query (Catalog.Sym (Catalog.tokens P.C)) P.K) := { c := qqi1, v := v, s := s ∘ DFunLike.coe e.a, t := Test.pull t (DFunLike.coe e.b) }
                                                                                   exact @id (Blend.Mix m (p qq1) (q qq1) (Blend.of m p q qq1)) (@Blend.val m _ _))
                                                                                | (set_option backward.isDefEq.respectTransparency false in
                                                                                   rename_i qqi1
                                                                                   let qq1 : (Query (Catalog.Sym (Catalog.tokens P.C)) P.K) := { c := qqi1, v := v, s := s, t := t }
                                                                                   exact @id (Blend.Mix m (p qq1) (q qq1) (Blend.of m p q qq1)) (@Blend.val m (p qq1) (q qq1))))
  bound v A _ h c := by apply m.abs (l.bound v A h c) (r.bound v A h c) <;> (first
                                                                             | (set_option backward.isDefEq.respectTransparency false in
                                                                                have qq1 := @Blend.val m (p { c := A.c, v := v, s := A.s, t := A.t }) (q { c := A.c, v := v, s := A.s, t := A.t })
                                                                                exact @id (Blend.Mix m (Db.cost p v A) (Db.cost q v A) (Db.cost (Blend.of m p q) v A)) qq1)
                                                                             | (set_option backward.isDefEq.respectTransparency false in
                                                                                rename_i qqi1
                                                                                exact @Blend.const m (qqi1 * Nat.cast P.s.M ^ 20 :)))
  fresh a := by apply m.abs (l.fresh a) (r.fresh a) <;> (first
                                                         | (set_option backward.isDefEq.respectTransparency false in
                                                            let qq1 := (Catalog.offer P.C).slot a
                                                            exact @id (Blend.Mix m (Db.rate p qq1 - P.rate a) (Db.rate q qq1 - P.rate a) (Db.rate (Blend.of m p q) qq1 - P.rate a)) (@Blend.add m _ _ _ _ _ _ (@Blend.val m _ _)
                                                              (@Blend.const m _)))
                                                         | (set_option backward.isDefEq.respectTransparency false in
                                                            exact @Blend.const m ((Nat.cast P.s.M)⁻¹)))

theorem local_blend {c e} (l : Db.Local p c e) (r : Db.Local q c e) :
    Db.Local (m.of p q) c e where
  zero v := by apply m.eq (l.zero v) (r.zero v) <;> (first
                                                     | (set_option backward.isDefEq.respectTransparency false in
                                                        let qq1 : (Query (Catalog.Sym (Catalog.tokens P.C)) P.K) := { c := c, v := v, s := 0, t := 0 }
                                                        exact @id (Blend.Mix m (p qq1) (q qq1) (Blend.of m p q qq1)) (@Blend.val m (p qq1) (q qq1)))
                                                     | (set_option backward.isDefEq.respectTransparency false in
                                                        exact @Blend.const m 0))
  stitch h := by apply m.le (l.stitch h) (r.stitch h) <;> (first
                                                           | (set_option backward.isDefEq.respectTransparency false in
                                                              rename_i qqi1 qqi2 _ _ qqi3 _ _
                                                              let qq1 : (Query (Catalog.Sym (Catalog.tokens P.C)) P.K) := { c := c, v := qqi1, s := qqi2, t := qqi3 }
                                                              exact @id (Blend.Mix m (p qq1) (q qq1) (Blend.of m p q qq1)) (@Blend.val m (p qq1) (q qq1)))
                                                           | (set_option backward.isDefEq.respectTransparency false in
                                                              rename_i qqi1 _ qqi2 qqi3 _ qqi4 qqi5
                                                              exact @id (Blend.Mix m (p { c := c, v := qqi1, s := qqi2, t := qqi4 } + p { c := c, v := none, s := qqi3, t := qqi5 })
                                                                (q { c := c, v := qqi1, s := qqi2, t := qqi4 } + q { c := c, v := none, s := qqi3, t := qqi5 })
                                                                (Blend.of m p q { c := c, v := qqi1, s := qqi2, t := qqi4 } + Blend.of m p q { c := c, v := none, s := qqi3, t := qqi5 })) (@Blend.add m _ _ _ _ _ _ (@Blend.val m _ _)
                                                                (@Blend.val m _ _))))
  scale k hk s t := by apply m.eq (l.scale k hk s t) (r.scale k hk s t) <;> (first
                                                                             | (set_option backward.isDefEq.respectTransparency false in
                                                                                let qq1 : (Query (Catalog.Sym (Catalog.tokens P.C)) P.K) := { c := c, v := none, s := k • s, t := Test.retime t fun x => k * x }
                                                                                exact @id (Blend.Mix m (p qq1) (q qq1) (Blend.of m p q qq1)) (@Blend.val m _ _))
                                                                             | (set_option backward.isDefEq.respectTransparency false in
                                                                                exact @id (Blend.Mix m (k * p { c := c, v := none, s := s, t := t }) (k * q { c := c, v := none, s := s, t := t })
                                                                                  (k * Blend.of m p q { c := c, v := none, s := s, t := t })) (@Blend.mul m _ _ _ k (@Blend.val m _ _))))
  upper h := by apply m.le (l.upper h) (r.upper h) <;> (first
                                                        | (set_option backward.isDefEq.respectTransparency false in
                                                           rename_i qqi1
                                                           let qq1 : (Query (Catalog.Sym (Catalog.tokens P.C)) P.K) := { c := c, v := none, s := qqi1, t := 0 }
                                                           exact @id (Blend.Mix m (p qq1) (q qq1) (Blend.of m p q qq1)) (@Blend.val m (p qq1) (q qq1)))
                                                        | (set_option backward.isDefEq.respectTransparency false in
                                                           rename_i qqi1
                                                           have qq3 := fun (qq1 : c.I) => have qq2 := (@Blend.val m (p { c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (c.slot qq1), v := none, s := 0, t := Test.exact 1 id })
                                                             (q { c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (c.slot qq1), v := none, s := 0, t := Test.exact 1 id }) :); (@Blend.mul _ _ _ _ (qqi1 qq1) qq2 :)
                                                           exact @id (Blend.Mix m (∑ i, qqi1 i * Db.rate p (c.slot i) + e) (∑ i, qqi1 i * Db.rate q (c.slot i) + e) (∑ i, qqi1 i * Db.rate (Blend.of m p q) (c.slot i) + e)) (Blend.add
                                                             (Blend.total qq3) (@Blend.const m e))))

theorem Prices.blend {a} (l : Prices E a p) (r : Prices E a q) :
    Prices E a (m.of p q) where
  supports c h := local_blend m (l.supports c h) (r.supports c h)
  cap t h := by apply m.le (l.cap t h) (r.cap t h) <;> (first
                                                        | (set_option backward.isDefEq.respectTransparency false in
                                                           exact @id (Blend.Mix m (Db.rkey p t) (Db.rkey q t) (Db.rkey (Blend.of m p q) t)) (@Blend.val m _ _))
                                                        | (set_option backward.isDefEq.respectTransparency false in
                                                           exact @Blend.const m (Shape.vol (Catalog.Tok.shape t))))
  abs_self t h := by apply m.le (l.abs_self t h) (r.abs_self t h) <;> (first
                                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                                          let qq1 := Bundle.single (Catalog.tokens P.C) t
                                                                          exact @id (Blend.Mix m (Db.diff p qq1 qq1) (Db.diff q qq1 qq1) (Db.diff (Blend.of m p q) qq1 qq1)) (@Blend.val m _ _))
                                                                       | (set_option backward.isDefEq.respectTransparency false in
                                                                          let qq1 := Scale.slack P.s (Shape.vol (Catalog.Tok.shape t))
                                                                          exact @id (Blend.Mix m (Db.rkey p t + qq1) (Db.rkey q t + qq1) (Db.rkey (Blend.of m p q) t + qq1)) (@Blend.add m _ _ _ _ _ _ (@Blend.val m _ _) (@Blend.const m _))))
  extra := m.mem (convex_convexHull ..) l.extra r.extra

theorem Cut.blend {f} (l : Cut p f) (r : Cut q f) :
    Cut (m.of p q) f where
  proj := by apply m.abs (l.proj) (r.proj) <;> (first
                                                | (set_option backward.isDefEq.respectTransparency false in
                                                   exact @id (Blend.Mix m (Db.proj p (Catalog.Fork.input f) - Db.rkey p (Catalog.Fork.i f)) (Db.proj q (Catalog.Fork.input f) - Db.rkey q (Catalog.Fork.i f)) (Db.proj (Blend.of m p q)
                                                     (Catalog.Fork.input f) - Db.rkey (Blend.of m p q) (Catalog.Fork.i f))) (@Blend.add m _ _ _ _ _ _ (@Blend.val m _ _) (@Blend.neg m _ _ _ (@Blend.val m _ _))))
                                                | (set_option backward.isDefEq.respectTransparency false in
                                                   exact @Blend.const m ((Nat.cast P.s.M)⁻¹)))
  rate := by apply m.abs (l.rate) (r.rate) <;> (first
                                                | (set_option backward.isDefEq.respectTransparency false in
                                                   have qq3 : (∀ (qq1 : (Catalog.Fork.src f).I), Blend.Mix m
                                                     (p { c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key ((Catalog.Fork.src f).slot qq1)), v := none, s := 0, t := Test.exact 1 id })
                                                     (q { c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key ((Catalog.Fork.src f).slot qq1)), v := none, s := 0, t := Test.exact 1 id })
                                                     (m.a * p { c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key
                                                                  ((Catalog.Fork.src f).slot qq1)), v := none, s := 0, t := Test.exact 1 id } + m.b * q { c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key ((Catalog.Fork.src f).slot qq1)), v := none, s := 0, t := Test.exact 1 id })) := fun
                                                     (qq1 : (Catalog.Fork.src f).I) =>
                                                     let qq2 : (Query (Catalog.Sym (Catalog.tokens P.C)) P.K) := (({ c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key
                                                                                                                       ((Catalog.Fork.src f).slot qq1)), v := none, s := 0, t := Test.exact 1 id } : (Query (Catalog.Sym
                                                     (Catalog.tokens P.C)) P.K)) :); (@Blend.val m (p qq2) (q qq2) :)
                                                   have qq4 := @Blend.val m (p { c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key (Catalog.Fork.k f)), v := none, s := 0, t := Test.exact 1 id })
                                                     (q { c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key (Catalog.Fork.k f)), v := none, s := 0, t := Test.exact 1 id })
                                                   have qq5 := @Blend.val m (p { c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key (Catalog.Fork.i f)), v := none, s := 0, t := Test.exact 1 id })
                                                     (q { c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key (Catalog.Fork.i f)), v := none, s := 0, t := Test.exact 1 id })
                                                   have qq6 := Blend.add (Blend.add (Blend.total qq3) (Blend.neg qq4)) (Blend.neg qq5)
                                                   exact @id (Blend.Mix m (SlotList.total (Catalog.Fork.src f) (Db.rkey p) - Db.rkey p (Catalog.Fork.k f) - Db.rkey p (Catalog.Fork.i f)) (SlotList.total (Catalog.Fork.src f)
                                                     (Db.rkey q) - Db.rkey q (Catalog.Fork.k f) - Db.rkey q (Catalog.Fork.i f)) (SlotList.total (Catalog.Fork.src f) (Db.rkey (Blend.of m p q)) - Db.rkey (Blend.of m p q)
                                                     (Catalog.Fork.k f) - Db.rkey (Blend.of m p q) (Catalog.Fork.i f))) qq6)
                                                | (set_option backward.isDefEq.respectTransparency false in
                                                   exact @Blend.const m ((Nat.cast P.s.M)⁻¹)))
  abs_ker := by apply m.le (l.abs_ker) (r.abs_ker) <;> (first
                                                        | (set_option backward.isDefEq.respectTransparency false in
                                                           let qq1 := Bundle.single (Catalog.tokens P.C) (Catalog.Fork.k f)
                                                           exact @id (Blend.Mix m (Db.minusK p (Catalog.Fork.input f) qq1) (Db.minusK q (Catalog.Fork.input f) qq1) (Db.minusK (Blend.of m p q) (Catalog.Fork.input f) qq1)) (@Blend.val m _ _))
                                                        | (set_option backward.isDefEq.respectTransparency false in
                                                           have qq3 : (∀ (qq1 : (Catalog.Fork.src f).I), Blend.Mix m
                                                             (p { c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key ((Catalog.Fork.src f).slot qq1)), v := none, s := 0, t := Test.exact 1 id })
                                                             (q { c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key ((Catalog.Fork.src f).slot qq1)), v := none, s := 0, t := Test.exact 1 id })
                                                             (m.a * p { c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key
                                                                          ((Catalog.Fork.src f).slot qq1)), v := none, s := 0, t := Test.exact 1 id } + m.b * q { c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key ((Catalog.Fork.src f).slot qq1)), v := none, s := 0, t := Test.exact 1 id })) := fun
                                                             (qq1 : (Catalog.Fork.src f).I) =>
                                                             let qq2 : (Query (Catalog.Sym (Catalog.tokens P.C)) P.K) := (({ c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key
                                                                                                                               ((Catalog.Fork.src f).slot qq1)), v := none, s := 0, t := Test.exact 1 id } : (Query (Catalog.Sym
                                                             (Catalog.tokens P.C)) P.K)) :); (@Blend.val m (p qq2) (q qq2) :)
                                                           let qq4 := Scale.slack P.s (Shape.vol (Catalog.Fork.shape f))
                                                           exact @id (Blend.Mix m (SlotList.total (Catalog.Fork.src f) (Db.rkey p) + qq4) (SlotList.total (Catalog.Fork.src f) (Db.rkey q) + qq4) (SlotList.total (Catalog.Fork.src f) (Db.rkey
                                                             (Blend.of m p q)) + qq4)) (Blend.add (Blend.total qq3) (@Blend.const m qq4))))
  abs_img := by apply m.le (l.abs_img) (r.abs_img) <;> (first
                                                        | (set_option backward.isDefEq.respectTransparency false in
                                                           let qq1 := Bundle.single (Catalog.tokens P.C) (Catalog.Fork.i f)
                                                           exact @id (Blend.Mix m (Db.minusI p qq1 (Catalog.Fork.input f)) (Db.minusI q qq1 (Catalog.Fork.input f)) (Db.minusI (Blend.of m p q) qq1 (Catalog.Fork.input f))) (@Blend.val m _ _))
                                                        | (set_option backward.isDefEq.respectTransparency false in
                                                           let qq1 := Scale.slack P.s (Shape.vol (Catalog.Fork.shape f))
                                                           exact @id (Blend.Mix m (Db.rkey p (Catalog.Fork.i f) + qq1) (Db.rkey q (Catalog.Fork.i f) + qq1) (Db.rkey (Blend.of m p q) (Catalog.Fork.i f) + qq1)) (@Blend.add m _ _ _ _ _ _
                                                             (@Blend.val m _ _) (@Blend.const m _))))

theorem Joint.Adds.blend {j} (l : Joint.Adds p j) (r : Joint.Adds q j) :
    Joint.Adds (m.of p q) j := by
  apply m.abs l r <;> (first
                       | (set_option backward.isDefEq.respectTransparency false in
                          let qq2 := j.list
                          have qq4 : (∀ (qq1 : qq2.I), Blend.Mix m (p { c := (qq2.slot qq1).c, v := j.v, s := (qq2.slot qq1).s, t := (qq2.slot qq1).t }) (q { c := (qq2.slot qq1).c, v := j.v, s := (qq2.slot qq1).s, t := (qq2.slot qq1).t })
                            (m.a * p { c := (qq2.slot qq1).c, v := j.v, s := (qq2.slot qq1).s, t := (qq2.slot qq1).t } + m.b * q { c := (qq2.slot qq1).c, v := j.v, s := (qq2.slot qq1).s, t := (qq2.slot qq1).t })) := fun (qq1 : qq2.I) =>
                            let qq3 : (Query (Catalog.Sym (Catalog.tokens P.C)) P.K) := (({ c := (qq2.slot qq1).c, v := j.v, s := (qq2.slot qq1).s, t := (qq2.slot qq1).t } : (Query (Catalog.Sym (Catalog.tokens P.C)) P.K)) :);
                            (@Blend.val m (p qq3) (q qq3) :)
                          let qq5 := Block.pi qq2.slot
                          have qq6 := @Blend.val m (p { c := qq5.c, v := j.v, s := qq5.s, t := qq5.t }) (q { c := qq5.c, v := j.v, s := qq5.s, t := qq5.t })
                          exact @id (Blend.Mix m (Db.cost p j.v qq5 - SlotList.total qq2 (Db.cost p j.v)) (Db.cost q j.v qq5 - SlotList.total qq2 (Db.cost q j.v)) (Db.cost (Blend.of m p q) j.v qq5 - SlotList.total qq2 (Db.cost
                            (Blend.of m p q) j.v))) (Blend.add qq6 (Blend.neg (Blend.total qq4))))
                       | (set_option backward.isDefEq.respectTransparency false in
                          exact @Blend.const m ((Nat.cast P.s.M)⁻¹)))

theorem Cap.blend {u v : P.C.Tok → ℝ} (l : P.Cap u) (r : P.Cap v) :
    P.Cap (m.of u v) where
  nn t := by apply m.le (l.nn t) (r.nn t) <;> (first
                                               | (set_option backward.isDefEq.respectTransparency false in
                                                  exact @Blend.const m 0)
                                               | (set_option backward.isDefEq.respectTransparency false in
                                                  exact @id (Blend.Mix m (u t) (v t) (Blend.of m u v t)) (@Blend.val m (u t) (v t))))
  le t := by apply m.le (l.le t) (r.le t) <;> (first
                                               | (set_option backward.isDefEq.respectTransparency false in
                                                  exact @id (Blend.Mix m (u t) (v t) (Blend.of m u v t)) (@Blend.val m (u t) (v t)))
                                               | (set_option backward.isDefEq.respectTransparency false in
                                                  exact @Blend.const m (Nat.cast P.s.G ^ 3 * Shape.vol (Catalog.Tok.shape t) :)))
  offer k := by apply m.le (l.offer k) (r.offer k) <;> (first
                                                        | (set_option backward.isDefEq.respectTransparency false in
                                                           have q1 := @Blend.val m (u (Catalog.Tok.seed k)) (v (Catalog.Tok.seed k))
                                                           exact @id (Blend.Mix m (u (Catalog.Tok.seed k)) (v (Catalog.Tok.seed k)) (Blend.of m u v (Catalog.Tok.seed k))) q1)
                                                        | (set_option backward.isDefEq.respectTransparency false in
                                                           exact @Blend.const m (P.cost (Catalog.Slot.key k))))

/-- Blend tables satisfying the quote laws. -/
theorem Book.Quoted.blend (l : B.Quoted E p) (r : B.Quoted E q) :
    B.Quoted E (m.of p q) where
  blanket := l.blanket.blend m r.blanket
  menu h := (l.menu h).blend m (r.menu h)
  cut h := (l.cut h).blend m (r.cut h)
  joint h := (l.joint h).blend m (r.joint h)

/-- Payoffs affine in block prices. -/
theorem Trade.payoff_blend (t : P.Trade) :
    m.Mix (t.payoff p) (t.payoff q) (t.payoff (m.of p q)) := by
  cases t with
  | reset => rw [payoff,payoff,payoff]; (set_option backward.isDefEq.respectTransparency false in
                                         rename_i qqi1 qqi2 qqi3 _ _
                                         have qq3 : (∀ (qq1 : qqi2.l.I), Blend.Mix m (p { c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key (qqi2.l.slot qq1)), v := none, s := 0, t := Test.exact 1 id })
                                           (q { c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key (qqi2.l.slot qq1)), v := none, s := 0, t := Test.exact 1 id })
                                           (m.a * p { c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key
                                                        (qqi2.l.slot qq1)), v := none, s := 0, t := Test.exact 1 id } + m.b * q { c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key
                                                                                                                                    (qqi2.l.slot qq1)), v := none, s := 0, t := Test.exact 1 id })) := fun (qq1 : qqi2.l.I) =>
                                           let qq2 : (Query (Catalog.Sym (Catalog.tokens P.C)) P.K) := (({ c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key
                                                                                                             (qqi2.l.slot qq1)), v := none, s := 0, t := Test.exact 1 id } : (Query (Catalog.Sym (Catalog.tokens P.C)) P.K)) :);
                                           (@Blend.val m (p qq2) (q qq2) :)
                                         have qq4 := @Blend.val m (p { c := Bundle.ctx (Bundle.prod qqi2 qqi3), v := none, s := 0, t := Test.exact 1 fun u r => (u r).1 - (u r).2 })
                                           (q { c := Bundle.ctx (Bundle.prod qqi2 qqi3), v := none, s := 0, t := Test.exact 1 fun u r => (u r).1 - (u r).2 })
                                         have qq5 := Blend.add (@Blend.mul _ _ _ _ 2 qq4) (Blend.neg (Blend.total qq3))
                                         have qq8 : (∀ (qq6 : qqi3.l.I), Blend.Mix m (p { c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key (qqi3.l.slot qq6)), v := none, s := 0, t := Test.exact 1 id })
                                           (q { c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key (qqi3.l.slot qq6)), v := none, s := 0, t := Test.exact 1 id })
                                           (m.a * p { c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key
                                                        (qqi3.l.slot qq6)), v := none, s := 0, t := Test.exact 1 id } + m.b * q { c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key
                                                                                                                                    (qqi3.l.slot qq6)), v := none, s := 0, t := Test.exact 1 id })) := fun (qq6 : qqi3.l.I) =>
                                           let qq7 : (Query (Catalog.Sym (Catalog.tokens P.C)) P.K) := (({ c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key
                                                                                                             (qqi3.l.slot qq6)), v := none, s := 0, t := Test.exact 1 id } : (Query (Catalog.Sym (Catalog.tokens P.C)) P.K)) :);
                                           (@Blend.val m (p qq7) (q qq7) :)
                                         let qq9 := -P.s.L
                                         have qq10 := @Blend.mul _ _ _ _ qq9 (Blend.add qq5 (Blend.neg (Blend.total qq8)))
                                         exact @id (Blend.Mix m (qq9 * (2 * Db.diff p qqi2 qqi3 - SlotList.total qqi2.l (Db.rkey p) - SlotList.total qqi3.l (Db.rkey p))) (qq9 * (2 * Db.diff q qqi2 qqi3 - SlotList.total qqi2.l
                                           (Db.rkey q) - SlotList.total qqi3.l (Db.rkey q))) (qq9 * (2 * Db.diff (Blend.of m p q) qqi2 qqi3 - SlotList.total qqi2.l (Db.rkey (Blend.of m p q)) - SlotList.total qqi3.l (Db.rkey
                                           (Blend.of m p q))))) qq10)
  | «cash» => rw [payoff,payoff,payoff]; (set_option backward.isDefEq.respectTransparency false in
                                          rename_i qqi1 _ qqi2 _
                                          have qq3 : (∀ (qq1 : qqi2.l.I), Blend.Mix m (p { c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key (qqi2.l.slot qq1)), v := none, s := 0, t := Test.exact 1 id })
                                            (q { c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key (qqi2.l.slot qq1)), v := none, s := 0, t := Test.exact 1 id })
                                            (m.a * p { c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key
                                                         (qqi2.l.slot qq1)), v := none, s := 0, t := Test.exact 1 id } + m.b * q { c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key
                                                                                                                                     (qqi2.l.slot qq1)), v := none, s := 0, t := Test.exact 1 id })) := fun (qq1 : qqi2.l.I) =>
                                            let qq2 : (Query (Catalog.Sym (Catalog.tokens P.C)) P.K) := (({ c := Ctx.single (Catalog.Sym (Catalog.tokens P.C)) (Catalog.Slot.key
                                                                                                              (qqi2.l.slot qq1)), v := none, s := 0, t := Test.exact 1 id } : (Query (Catalog.Sym (Catalog.tokens P.C)) P.K)) :);
                                            (@Blend.val m (p qq2) (q qq2) :)
                                          let qq4 := P.s.L
                                          let qq6 := Catalog.offer P.C
                                          have qq8 : (∀ (qq5 : P.roll.Ω), Blend.Mix m (p { c := Ctx.prod (Bundle.ctx qqi2) (Rename.ctx qq6 (Bundle.ctx qqi1.noise)), v := none, s := 0, t := Test.exact 1 fun u j => DFunLike.coe
                                                                                             (qqi1.test qq5) (u.1 j, u.2 j) })
                                            (q { c := Ctx.prod (Bundle.ctx qqi2) (Rename.ctx qq6 (Bundle.ctx qqi1.noise)), v := none, s := 0, t := Test.exact 1 fun u j => DFunLike.coe (qqi1.test qq5) (u.1 j, u.2 j) })
                                            (m.a * p { c := Ctx.prod (Bundle.ctx qqi2) (Rename.ctx qq6 (Bundle.ctx qqi1.noise)), v := none, s := 0, t := Test.exact 1 fun u j => DFunLike.coe (qqi1.test qq5)
                                                         (u.1 j, u.2 j) } + m.b * q { c := Ctx.prod (Bundle.ctx qqi2) (Rename.ctx qq6 (Bundle.ctx qqi1.noise)), v := none, s := 0, t := Test.exact 1 fun u j => DFunLike.coe (qqi1.test qq5)
                                                                                        (u.1 j, u.2 j) })) := fun (qq5 : P.roll.Ω) =>
                                            let qq7 : (Query (Catalog.Sym (Catalog.tokens P.C)) P.K) := (({ c := Ctx.prod (Bundle.ctx qqi2) (Rename.ctx qq6 (Bundle.ctx qqi1.noise)), v := none, s := 0, t := Test.exact 1 fun u j =>
                                                                                                              DFunLike.coe (qqi1.test qq5) (u.1 j, u.2 j) } : (Query (Catalog.Sym (Catalog.tokens P.C)) P.K)) :);
                                            (@Blend.val m (p qq7) (q qq7) :)
                                          let qq9 := 2 * qq4
                                          have qq10 := Blend.neg (@Blend.mul _ _ _ _ qq9 (Blend.avg qq8))
                                          have qq11 := Blend.add (@Blend.mul _ _ _ _ qq4 (Blend.total qq3)) qq10
                                          let qq12 := 1 + Scale.disc P.s
                                          have qq13 := @Blend.div _ _ _ _ qq12 (Blend.add qq11 (@Blend.const m (-qqi1.S)))
                                          exact @id (Blend.Mix m ((qq4 * SlotList.total qqi2.l (Db.rkey p) - qq9 * Coupon.ask qqi1 qq6 p qqi2 - qqi1.S) / qq12) ((qq4 * SlotList.total qqi2.l
                                            (Db.rkey q) - qq9 * Coupon.ask qqi1 qq6 q qqi2 - qqi1.S) / qq12) ((qq4 * SlotList.total qqi2.l (Db.rkey (Blend.of m p q)) - qq9 * Coupon.ask qqi1 qq6 (Blend.of m p q) qqi2 - qqi1.S) / qq12)) qq13)
  | split f g earn => cases earn <;> rw [payoff,payoff,payoff] <;> (first
                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                       exact @Blend.const m 0)
                                                                    | (set_option backward.isDefEq.respectTransparency false in
                                                                       have qq2 := @Blend.val m (p { c := (Bundle.proj (Catalog.Fork.input f) 0 P.s.B).c, v := none, s := (Bundle.proj (Catalog.Fork.input f) 0 P.s.B).s, t := (Bundle.proj
                                                                                                       (Catalog.Fork.input f) 0 P.s.B).t })
                                                                         (q { c := (Bundle.proj (Catalog.Fork.input f) 0 P.s.B).c, v := none, s := (Bundle.proj (Catalog.Fork.input f) 0 P.s.B).s, t := (Bundle.proj
                                                                                (Catalog.Fork.input f) 0 P.s.B).t })
                                                                       have qq5 := fun (qq1 : P.K.V) => have qq3 := (@Blend.val m
                                                                         (p { c := (Bundle.proj (Catalog.Fork.input f) 0 P.s.B).c, v := some qq1, s := (Bundle.proj (Catalog.Fork.input f) 0 P.s.B).s, t := (Bundle.proj
                                                                                (Catalog.Fork.input f) 0 P.s.B).t }) (q { c := (Bundle.proj (Catalog.Fork.input f) 0 P.s.B).c, v := some qq1, s := (Bundle.proj
                                                                                                                            (Catalog.Fork.input f) 0 P.s.B).s, t := (Bundle.proj (Catalog.Fork.input f) 0 P.s.B).t }) :);
                                                                         (@Blend.mul _ _ _ _ (P.K.wt qq1) (Blend.add qq2 (Blend.neg qq3)) :)
                                                                       exact @id (Blend.Mix m (Db.rebate p P.s.B (Catalog.Fork.input f)) (Db.rebate q P.s.B (Catalog.Fork.input f)) (Db.rebate (Blend.of m p q) P.s.B (Catalog.Fork.input f)))
                                                                         (Blend.total qq5)))

end OAI.NumberTheory.EllipticRank.Inv.Palette

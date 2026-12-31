/-
  T330 piece 3479. found/Pnp3479 -- chain 3, step 18t-11h-20x(c5d-8): the value bound of the layer term.
  layerT S l (Pnp3304) runs over the slot list from the right; at a slot x with tail tl it puts in front the gate
  gateAtT l (N - (|tl| + 1)) x, which keeps the slot's gate when its time is l and otherwise is the pass gate reading that
  wire. Every value met is bounded by the code of the final layer list or of the slot list: the accumulated lists are
  tails of the result (lrec_all, with the step consing in front), a slot and its tail lie inside the slot list
  (mem_suf, code_suf'), the times, the level l and the slot count are at most M, and the pass gate has code length
  24k + 98 for its wire k (pass_code). So VB W (layerT S l) holds when 8 <= W, 6M + 2 <= W, 24M + 98 <= W and the result
  code is at most W (vb_layerT).
    * Suf, mem_suf, len_suf, code_suf', lrec_all, pass_code, vb_layerT.
  CIC dependence: none.
-/
import found.Pnp3304
import found.Pnp3404
import found.Pnp3405
import found.Pnp3002
import found.Pnp3003
import found.Pnp3011
import found.Pnp3154
import found.Pnp3445
import lib.Semi
namespace Found.Pnp3479
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2986
open Found.Pnp2989 (lenT den_len)
open Found.Pnp2987 (ren den_ren)
open Found.Pnp3001 (VB vb_res)
open Found.Pnp3304 (lgTy slTy gateAtT passT layerT wk3 agree_wk3)
open Found.Pnp3404 (cl cr memc)

/-- u is a suffix of L. -/
def Suf {A : Type} (u L : List A) : Prop := Exists fun v : List A => v ++ u = L

theorem mem_suf {A : Type} (x : A) (tl : List A) : forall v : List A, List.Mem x (v ++ x :: tl)
  | [] => List.Mem.head tl
  | _ :: v => List.Mem.tail _ (mem_suf x tl v)

theorem len_suf {A : Type} (u : List A) : forall v : List A, u.length <= (v ++ u).length
  | [] => Nat.le_refl _
  | _ :: v => Nat.le_succ_of_le (len_suf u v)

theorem code_suf' {t : Ty} (u : List (Ty.D t)) (L : List (Ty.D t)) (h : Suf u L) :
    (cV (vc (.list t) u)).length <= (cV (vc (.list t) L)).length :=
  match h with
  | ⟨v, e⟩ => e ▸ Found.Pnp3405.code_suf u v

/-- **a bounded fold result bounds every step of the fold.** -/
theorem lrec_all {A B : Type} (z : B) (f : A -> List A -> B -> B) (c : B -> Nat) (W : Nat) (P : A -> List A -> B -> Prop)
    (hm : forall x tl acc, c acc <= c (f x tl acc)) :
    forall L : List A, (forall x tl acc, Suf (x :: tl) L -> c (f x tl acc) <= W -> P x tl acc) -> c (lrec z f L) <= W ->
      lrec True (fun x tl q => q /\ P x tl (lrec z f tl)) L
  | [], _, _ => True.intro
  | x :: tl, hP, hc =>
    ⟨lrec_all z f c W P hm tl (fun x' tl' acc hs hc' =>
        match hs with
        | ⟨v, e⟩ => hP x' tl' acc ⟨x :: v, congrArg (List.cons x) e⟩ hc')
      (Nat.le_trans (hm x tl (lrec z f tl)) hc),
     hP x tl (lrec z f tl) ⟨[], rfl⟩ hc⟩

theorem e98 (k : Nat) : 38 + 38 + 2 + (6 * k + 2 + (6 * k + 2) + 2 + 2 + (6 * k + 2 + (6 * k + 2) + 2 + 2) + 2 + 2) = 24 * k + 98 := by lib_nat

theorem pass_code (k : Nat) :
    (cV (vc lgTy (((((2 : Nat), ((0 : Nat), (0 : Nat))), [((k : Nat), false)]) : Ty.D lgTy)))).length = 24 * k + 98 := by
  show (Found.Pnp4.enc (cV (vc (.prod .nat (.prod .nat .nat)) ((2 : Nat), ((0 : Nat), (0 : Nat)))))
    (Found.Pnp4.enc (Found.Pnp4.enc (cV (vcN k)) (cV (vcB false))) (cV .nil))).length = _
  rw [Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Pnp2999.cvN_len]
  have g38 : (cV (vc (.prod .nat (.prod .nat .nat)) ((2 : Nat), ((0 : Nat), (0 : Nat))))).length = 38 := rfl
  have gb : (cV (vcB false)).length = 2 := rfl
  have gn : (cV Found.Pnp2963.V.nil).length = 2 := rfl
  rw [g38, gb, gn]
  exact e98 k

variable {G : List Ty}

/-- **the value bound of the layer term.** -/
theorem vb_layerT (W M : Nat) (h8 : 8 <= W) (hM : 6 * M + 2 <= W) (hP : 24 * M + 98 <= W)
    (S : Tm G (.list slTy)) (l : Tm G .nat) (r : Env G) (hS : VB W S r) (hl : VB W l r)
    (hlM : Nat.le (den l r) M) (hN : (den S r).length <= M) (ht : forall a, List.Mem a (den S r) -> Nat.le a.1 M)
    (hout : (cV (vc (.list lgTy) (den (layerT S l) r))).length <= W) : VB W (layerT S l) r := by
  have cS : (cV (vc (.list slTy) (den S r))).length <= W := vb_res W S r hS
  refine ⟨hout, hS, Nat.le_trans (Nat.le_trans (Nat.le_succ 2) (Nat.le_add_left 3 5)) h8, ?_⟩
  refine lrec_all _ _ (fun acc => (cV (vc (.list lgTy) acc)).length) W
    (fun x tl acc => VB W (Tm.cons (gateAtT (ren l (wk3 (a := .list lgTy) (b := slTy) (c := .list slTy)))
      (subT (lenT (ren S (wk3 (a := .list lgTy) (b := slTy) (c := .list slTy))))
        (Tm.succ (lenT (Tm.var (G := .list lgTy :: slTy :: .list slTy :: G) (.s (.s .z))))))
      (Tm.var (G := .list lgTy :: slTy :: .list slTy :: G) (.s .z)))
      (Tm.var (G := .list lgTy :: slTy :: .list slTy :: G) .z)) (Env.cons (t := .list lgTy) acc (Env.cons (t := slTy) x (Env.cons (t := .list slTy) tl r))))
    (fun x tl acc => Found.Pnp3154.code_tail lgTy _ acc) (den S r) ?_ hout
  intro x tl acc hsuf hc
  have hA := agree_wk3 (a := .list lgTy) (b := slTy) (c := .list slTy) r acc x tl
  have mx : List.Mem x (den S r) := match hsuf with | ⟨v, e⟩ => e ▸ mem_suf x tl v
  have cx : (cV (vc slTy x)).length <= W := Nat.le_trans (memc x _ mx) cS
  have ctl : (cV (vc (.list slTy) tl)).length <= W :=
    Nat.le_trans (Nat.le_trans (Found.Pnp3154.code_tail slTy x tl) (code_suf' _ _ hsuf)) cS
  have ltl : tl.length + 1 <= M := Nat.le_trans (match hsuf with | ⟨v, e⟩ => e ▸ len_suf (x :: tl) v) hN
  have cacc : (cV (vc (.list lgTy) acc)).length <= W := Nat.le_trans (Found.Pnp3154.code_tail lgTy _ acc) hc
  have chd := Nat.le_trans (Found.Pnp3445.code_head lgTy _ acc) hc
  have vS : VB W (ren S wk3) (Env.cons (t := .list lgTy) acc (Env.cons (t := slTy) x (Env.cons (t := .list slTy) tl r))) := Found.Pnp3011.vb_ren W S wk3 r _ hA hS
  have dS : den (ren S wk3) (Env.cons (t := .list lgTy) acc (Env.cons (t := slTy) x (Env.cons (t := .list slTy) tl r))) = den S r := den_ren S wk3 r _ hA
  have vA : VB W (lenT (ren S wk3)) (Env.cons (t := .list lgTy) acc (Env.cons (t := slTy) x (Env.cons (t := .list slTy) tl r))) :=
    Found.Pnp3003.vb_len W _ _ vS (by rw [dS]; exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hN) 2) hM)
  have dA : den (lenT (ren S wk3)) (Env.cons (t := .list lgTy) acc (Env.cons (t := slTy) x (Env.cons (t := .list slTy) tl r))) = (den S r).length := by
    rw [den_len, dS]
  have vT : VB W (Tm.var (G := .list lgTy :: slTy :: .list slTy :: G) (.s (.s .z))) (Env.cons (t := .list lgTy) acc (Env.cons (t := slTy) x (Env.cons (t := .list slTy) tl r))) := ctl
  have tM : tl.length <= M := Nat.le_trans (Nat.le_succ _) ltl
  have vB : VB W (Tm.succ (lenT (Tm.var (G := .list lgTy :: slTy :: .list slTy :: G) (.s (.s .z)))))
      (Env.cons (t := .list lgTy) acc (Env.cons (t := slTy) x (Env.cons (t := .list slTy) tl r))) := by
    refine ⟨?_, Found.Pnp3003.vb_len W _ _ vT (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 tM) 2) hM)⟩
    show (cV (vcN (Nat.succ (den (lenT (Tm.var (G := .list lgTy :: slTy :: .list slTy :: G) (.s (.s .z))))
      (Env.cons (t := .list lgTy) acc (Env.cons (t := slTy) x (Env.cons (t := .list slTy) tl r))))))).length <= W
    rw [den_len]
    exact Found.Pnp3002.nb M W hM _ ltl
  have vK := Found.Pnp3002.vb_sub M W hM _ _ _ vA vB (by rw [dA]; exact hN)
  have kM : Nat.le (den (subT (lenT (ren S wk3)) (Tm.succ (lenT (Tm.var (G := .list lgTy :: slTy :: .list slTy :: G) (.s (.s .z))))))
      (Env.cons (t := .list lgTy) acc (Env.cons (t := slTy) x (Env.cons (t := .list slTy) tl r)))) M := by
    rw [den_sub, dA]; exact Nat.le_trans (Found.Pnp3002.sub_le' _ _) hN
  have vx : VB W (Tm.var (G := .list lgTy :: slTy :: .list slTy :: G) (.s .z)) (Env.cons (t := .list lgTy) acc (Env.cons (t := slTy) x (Env.cons (t := .list slTy) tl r))) := cx
  have vF : VB W (Tm.fst (Tm.var (G := .list lgTy :: slTy :: .list slTy :: G) (.s .z))) (Env.cons (t := .list lgTy) acc (Env.cons (t := slTy) x (Env.cons (t := .list slTy) tl r))) :=
    ⟨Nat.le_trans (cl x) cx, vx⟩
  have vL : VB W (ren l wk3) (Env.cons (t := .list lgTy) acc (Env.cons (t := slTy) x (Env.cons (t := .list slTy) tl r))) := Found.Pnp3011.vb_ren W l wk3 r _ hA hl
  have dL : den (ren l wk3) (Env.cons (t := .list lgTy) acc (Env.cons (t := slTy) x (Env.cons (t := .list slTy) tl r))) = den l r := den_ren l wk3 r _ hA
  have vC := Found.Pnp3002.vb_beq M W h8 hM _ _ _ vF vL (ht x mx) (by rw [dL]; exact hlM)
  -- the pass branch
  have pc : (cV (vc lgTy (((((2 : Nat), ((0 : Nat), (0 : Nat))), [(den (subT (lenT (ren S wk3)) (Tm.succ (lenT (Tm.var (G := .list lgTy :: slTy :: .list slTy :: G) (.s (.s .z))))))
      (Env.cons (t := .list lgTy) acc (Env.cons (t := slTy) x (Env.cons (t := .list slTy) tl r))), false)]) : Ty.D lgTy)))).length <= W := by
    exact Nat.le_trans (Nat.le_of_eq (pass_code _)) (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 24 kM) 98) hP)
  have p1 := Nat.le_trans (cl (a := Ty.prod .nat (.prod .nat .nat)) (b := .list (.prod .nat .bool)) _) pc
  have p2 := Nat.le_trans (cr (a := Ty.prod .nat (.prod .nat .nat)) (b := .list (.prod .nat .bool)) _) pc
  have p21 := Nat.le_trans (Found.Pnp3445.code_head (.prod .nat .bool) _ []) p2
  have p211 := Nat.le_trans (cl (a := Ty.nat) (b := .bool) _) p21
  have p212 := Nat.le_trans (cr (a := Ty.nat) (b := .bool) _) p21
  have p11 := Nat.le_trans (cl (a := Ty.nat) (b := .prod .nat .nat) _) p1
  have p12 := Nat.le_trans (cr (a := Ty.nat) (b := .prod .nat .nat) _) p1
  have p121 := Nat.le_trans (cl (a := Ty.nat) (b := .nat) _) p12
  have p122 := Nat.le_trans (cr (a := Ty.nat) (b := .nat) _) p12
  have c1 : (cV (vc .nat (1 : Nat))).length <= W := Nat.le_trans (Nat.le_add_left 8 6) p11
  have c0 : (cV (vc .nat (0 : Nat))).length <= W := Nat.le_trans (Nat.le_add_left 2 6) c1
  have cn : (cV (vc (.list (.prod .nat .bool)) [])).length <= W := c0
  refine ⟨hc, ⟨chd, vC, ⟨Nat.le_trans (cr x) cx, vx⟩,
    ⟨pc, ⟨p1, ⟨p11, ⟨c1, c0⟩⟩, ⟨p12, p121, p122⟩⟩, ⟨p2, ⟨p21, vK, p212⟩, cn⟩⟩⟩, cacc⟩

end Found.Pnp3479

#print axioms Found.Pnp3479.mem_suf
#print axioms Found.Pnp3479.len_suf
#print axioms Found.Pnp3479.code_suf'
#print axioms Found.Pnp3479.lrec_all
#print axioms Found.Pnp3479.e98
#print axioms Found.Pnp3479.pass_code
#print axioms Found.Pnp3479.vb_layerT

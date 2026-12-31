/-
  T330 piece 3488. found/Pnp3488 -- chain 3, step 18t-11h-20x(c5d-11d): the value bound of the layer list with the
  slot count from the slot list.
  For the layer list glOfT S R ps kd B (tFS Lm S) (Lm + 1) (Pnp3487) every bound follows from one number c: if the slot
  list S, the round count R, the period list ps, the default modulus kd, the input count B and Lm all have value bound
  c, and R, kd, B, Lm and the periods are at most c, then the slot count |S|, every slot time and every slot code are at
  most c (they sit inside the code of S: len_le_vc, nat_le_code, code_mem), the slot-count number is at most 3 Pc c
  with Pc c = 2 (c + 1) c (tv_le), and with Mg c and Wg c below the layer list has value bound Wg c (vb_glS): the slot
  count term by Pnp3487 vb_tFS, the layer list by Pnp3483 vb_glOfT, its output code by Pnp3485 gl_code made monotone
  in the slot count, input count, slot-count number and length (eb_mono, gl_mono).
    * Pc, Mg, EB, eb_mono, gl_mono, GLg, Wg, tv_le, vb_glS.
  CIC dependence: none.
-/
import found.Pnp3487
import found.Pnp3483
import found.Pnp3485
import found.Pnp3248
import found.Pnp3214
import found.Pnp3155
import found.Pnp2643
namespace Found.Pnp3488
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2989 (lenT den_len)
open Found.Pnp3001 (VB vb_res)
open Found.Pnp3046 (numT den_numT)
open Found.Pnp3048 (mulT den_mulT den_depthT)
open Found.Pnp3304 (slTy encSl)
open Found.Pnp3306 (glTy encGL glOfT den_glOfT)
open Found.Pnp3486 (stc)
open Found.Pnp3487 (tFS)
open LibAccTimedSlots (Slot)

def Pc (c : Nat) : Nat := 2 * (c + 1) * c

def Mg (c : Nat) : Nat :=
  (Pc c + Pc c + 2) + (Pc c + Pc c + 2) + (3 * Pc c + ((2 * (c + 1) + 3) + (c + 2)))

/-- the entry bound of Pnp3485 gl_code. -/
def EB (s0 c M K n t : Nat) : Nat :=
  (s0 * (c + (24 * M + 98) + (c + (24 * M + 98)) + 2) + 2) + (s0 * (c + (24 * M + 98) + (c + (24 * M + 98)) + 2) + 2) + 2 +
    ((6 * K + 2) + (6 * K + 2) + 2 + ((6 * n + 2) + (6 * n + 2) + 2 + (6 * t + 2)))

theorem eb_mono (c M K s0 s1 n n1 t t1 : Nat) (hs : s0 <= s1) (hn : n <= n1) (ht : t <= t1) :
    EB s0 c M K n t <= EB s1 c M K n1 t1 := by
  have hA : s0 * (c + (24 * M + 98) + (c + (24 * M + 98)) + 2) + 2 <= s1 * (c + (24 * M + 98) + (c + (24 * M + 98)) + 2) + 2 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) 2
  have hn6 : 6 * n + 2 <= 6 * n1 + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 6 hn) 2
  have ht6 : 6 * t + 2 <= 6 * t1 + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 6 ht) 2
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hA hA) 2)
    (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hn6 hn6) 2) ht6) _)

theorem gl_mono (L L1 E E1 : Nat) (hL : L <= L1) (hE : E <= E1) : L * (E + E + 2) + 2 <= L1 * (E1 + E1 + 2) + 2 :=
  Nat.add_le_add_right (Nat.mul_le_mul hL (Nat.add_le_add_right (Nat.add_le_add hE hE) 2)) 2

def GLg (c : Nat) : Nat := (c + 1) * (EB c c c c c (Mg c) + EB c c c c c (Mg c) + 2) + 2

def Wg (c : Nat) : Nat :=
  (3 * (6 * Mg c + 2) + 2) + ((24 * Mg c + 98) + (stc (Mg c) + ((6 * c + 2) + (c + GLg c))))

theorem pos (x a b : Nat) (h : x <= b) : x <= a + b := Nat.le_trans h (Nat.le_add_left b a)

section
variable {G : List Ty}

/-- the slot-count number is at most 3 Pc c. -/
theorem tv_le (Lm : Tm G .nat) (S : Tm G (.list slTy)) (r : Env G) (c l : Nat) (hle : den Lm r = l) (hl : l <= c)
    (hs : (den S r).length <= c) : Nat.le (den (tFS Lm S) r) (3 * Pc c) := by
  unfold tFS
  rw [den_mulT, den_numT, den_depthT, den_mulT, den_mulT, den_numT, den_len]
  show Nat.mul 3 (LibAccAmpDepth.depth (Nat.mul (Nat.mul 2 (Nat.succ (den Lm r))) (den S r).length)) <= 3 * Pc c
  rw [hle]
  exact Nat.mul_le_mul_left 3 (Nat.le_trans (Found.Pnp3487.depth_le _)
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.succ_le_succ hl)) hs))

/-- **the value bound of the layer list with the slot count from the slot list.** -/
theorem vb_glS (S : Tm G (.list slTy)) (R kd B Lm : Tm G .nat) (ps : Tm G (.list .nat)) (r : Env G) (S0 : List Slot)
    (hS : den S r = S0.map encSl) (c : Nat)
    (hSv : VB c S r) (hR : VB c R r) (hps : VB c ps r) (hkd : VB c kd r) (hB : VB c B r) (hLm : VB c Lm r)
    (Rv kv bv l : Nat) (hRe : den R r = Rv) (hke : den kd r = kv) (hbe : den B r = bv) (hle : den Lm r = l)
    (hRc : Rv <= c) (hkc : kv <= c) (hbc : bv <= c) (hlc : l <= c) (hpc : forall a, List.Mem a (den ps r) -> Nat.le a c) :
    VB (Wg c) (glOfT S R ps kd B (tFS Lm S) (.succ Lm)) r := by
  have hcS : (cV (vc (.list slTy) (den S r))).length <= c := vb_res c S r hSv
  have hsc : (den S r).length <= c := Nat.le_trans (Found.Pnp3214.len_le_vc slTy _) hcS
  have hs0 : S0.length <= c := by
    have e := Found.Pnp3088.map_len encSl S0
    rw [← hS] at e
    rw [← e]; exact hsc
  have hcW : c <= Wg c := pos _ _ _ (pos _ _ _ (pos _ _ _ (pos _ _ _ (Nat.le_add_right c _))))
  have h6W : 6 * c + 2 <= Wg c := pos _ _ _ (pos _ _ _ (pos _ _ _ (Nat.le_add_right _ _)))
  have hGW : GLg c <= Wg c := pos _ _ _ (pos _ _ _ (pos _ _ _ (pos _ _ _ (Nat.le_add_left _ c))))
  have h3W : 3 * (6 * Mg c + 2) + 2 <= Wg c := Nat.le_add_right _ _
  have hPW : 24 * Mg c + 98 <= Wg c := pos _ _ _ (Nat.le_add_right _ _)
  have hstW : stc (Mg c) <= Wg c := pos _ _ _ (pos _ _ _ (Nat.le_add_right _ _))
  have h8 : 8 <= Wg c := Nat.le_trans (Nat.le_trans (Nat.le_of_ble_eq_true rfl : 8 <= 98) (Nat.le_add_left 98 _)) hPW
  have mono : forall {t : Ty} (tm : Tm G t), VB c tm r -> VB (Wg c) tm r := fun tm h => Found.Pnp3248.vb_mono c (Wg c) hcW tm r h
  have hPP : 2 * (l + 1) * (den S r).length <= Pc c := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.succ_le_succ hlc)) hsc
  have hMP : (Pc c + Pc c + 2) + (Pc c + Pc c + 2) <= Mg c := Nat.le_add_right _ _
  have hM3 : 3 * Pc c <= Mg c := pos _ _ _ (Nat.le_add_right _ _)
  have hMl : 2 * (c + 1) + 3 <= Mg c := pos _ _ _ (pos _ _ _ (Nat.le_add_right _ _))
  have hMc : c + 2 <= Mg c := pos _ _ _ (pos _ _ _ (Nat.le_add_left _ _))
  have hcM : c <= Mg c := Nat.le_trans (Nat.le_add_right c 2) hMc
  have vt : VB (Wg c) (tFS Lm S) r :=
    Found.Pnp3487.vb_tFS (Wg c) (Mg c) h8 h3W hstW Lm S r (mono Lm hLm) (mono S hSv) l (den S r).length hle rfl
      (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.succ_le_succ hlc)) 3) hMl)
      (Nat.le_trans (Nat.mul_le_mul_left 3 hPP) hM3)
      (Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hPP hPP) 2)
        (Nat.add_le_add_right (Nat.add_le_add hPP hPP) 2)) hMP)
      (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hsc) 2) h6W)
  have vL : VB (Wg c) (Tm.succ Lm) r := by
    refine ⟨?_, mono Lm hLm⟩
    show (cV (vc .nat (Nat.succ (den Lm r)))).length <= Wg c
    rw [hle]
    exact Found.Pnp3002.nb (Mg c) (Wg c) (Found.Pnp3159.le3 (6 * Mg c + 2) (Wg c) h3W) (l + 1)
      (Nat.le_trans (Nat.le_trans (Nat.succ_le_succ hlc) (Nat.add_le_add_left (Nat.le_succ 1) c)) hMc)
  have htv := tv_le Lm S r c l hle hlc hsc
  refine Found.Pnp3483.vb_glOfT (Wg c) (Mg c) h8 h3W hPW S R ps kd B (tFS Lm S) (.succ Lm) r (mono S hSv) (mono R hR)
    (mono ps hps) (mono kd hkd) (mono B hB) vt vL ?_ ?_ (Nat.le_trans hsc hcM) ?_ ?_
  · show Nat.le (Nat.succ (den Lm r)) (Mg c)
    rw [hle]
    exact Nat.le_trans (Nat.le_trans (Nat.succ_le_succ hlc) (Nat.add_le_add_left (Nat.le_succ 1) c)) hMc
  · show Nat.le (Nat.add (den R r) 2) (Mg c)
    rw [hRe]; exact Nat.le_trans (Nat.add_le_add_right hRc 2) hMc
  · intro a ha
    exact Nat.le_trans (Nat.le_trans (Found.Pnp3214.nat_le_code a.1)
      (Nat.le_trans (Found.Pnp3404.cl (a := .nat) (b := Found.Pnp3304.lgTy) a)
        (Nat.le_trans (Found.Pnp3155.code_mem slTy ha) hcS))) hcM
  · rw [den_glOfT _ _ _ _ _ _ _ r S0 hS]
    have hcs : forall s, List.Mem s S0 -> Found.Pnp3485.cS s <= c := fun s hm =>
      Nat.le_trans (Found.Pnp3155.code_mem slTy (Found.Pnp2643.mem_map' encSl s S0 hm)) (hS ▸ hcS)
    have hpsK : forall a : Nat, List.Mem a (den ps r) -> a <= c := hpc
    refine Nat.le_trans (Found.Pnp3485.gl_code S0 (den R r) (den ps r) (den kd r) (den B r) (den (tFS Lm S) r) c c c
      (den (Tm.succ Lm) r) hcs hs0 hpsK (by rw [hke]; exact hkc)) (Nat.le_trans ?_ hGW)
    show (Nat.succ (den Lm r)) * (EB S0.length c c c (den B r) (den (tFS Lm S) r) + EB S0.length c c c (den B r) (den (tFS Lm S) r) + 2) + 2 <= GLg c
    rw [hle]
    exact gl_mono (l + 1) (c + 1) _ _ (Nat.succ_le_succ hlc)
      (eb_mono c c c S0.length c (den B r) c (den (tFS Lm S) r) (Mg c) hs0 (by rw [hbe]; exact hbc) (Nat.le_trans htv hM3))
end

end Found.Pnp3488

#print axioms Found.Pnp3488.eb_mono
#print axioms Found.Pnp3488.gl_mono
#print axioms Found.Pnp3488.pos
#print axioms Found.Pnp3488.tv_le
#print axioms Found.Pnp3488.vb_glS

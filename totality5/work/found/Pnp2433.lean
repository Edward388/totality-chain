/-
  T330 piece 2433. found/Pnp2433 -- the Cook-form nondeterministic time hierarchy (cell 3, step (S0')).

  cook_hier: CookHierS (k + 1) 4 -- the language LG (k + 1) of the diagonal decider is in NTs (k + 5) (Pnp2426.g_nts)
  and not in NTs (k + 1). Suppose a verifier D for V within pw a c (k + 1) decides it. Code its bounded-witness wrapper
  H = hP a (k + 1) c D (Pnp2429, well formed) with padding tr P0, P0 = KR a c k * 3^(k+1), as the header c0, and look
  at the inputs z_n = Z0 c0 ++ 1^n (Žák's lazy diagonal). Below the end (|z_n| < 2^R) the decider answers as the
  universal verifier, which by record faithfulness (Pnp2432.faith) answers as V on z_n ++ [1] = z_(n+1), so
  LG z_n <-> LG z_(n+1) (step). At the end |z_N| = 2^R the decider answers not scanB, and scanB answers LG z_0
  (Pnp2416.scan_iff); the chain LG z_0 <-> LG z_N then contradicts itself.
    * bassoc, bapp, z0_app, zz, take_zz, len_zz, zz_succ, end_false, end_true, uR_false, aG_pos, pw_big, bool_iff,
      lg_uR, lg_end, step, chain, no_nts, cook_hier.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2432
import lib.Semi

namespace Found.Pnp2433

set_option autoImplicit false

open Found.Pnp20 (Ins)
open Found.Pnp23 (tr tr_len)
open Found.Pnp4 (enc)
open Found.Pnp2337 (pw)
open Found.Pnp2372 (NTs CookHierS)
open Found.Pnp2400 (uR)
open Found.Pnp2409 (endB Rof)
open Found.Pnp2412 (Z0)
open Found.Pnp2416 (scanB)
open Found.Pnp2417 (Ef Bv)
open Found.Pnp2424 (vG)
open Found.Pnp2425 (aG cG GK)
open Found.Pnp2426 (LG bG lg_iff vg_enc g_nts)
open Found.Pnp2429 (hP h_wf)
open Found.Pnp2431 (KR)

theorem bassoc : forall (a b c : List Bool), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (bassoc a b c)

theorem bapp : forall (t c r : List Bool), (t ++ (false :: c)) ++ r = (t ++ [false]) ++ (c ++ r)
  | [], _, _ => rfl
  | x :: t, c, r => congrArg (List.cons x) (bapp t c r)

theorem z0_app (c r : List Bool) : Z0 c ++ r = Found.Pnp238.unC c.length ++ (c ++ r) :=
  bapp (tr c.length) c r

def zz (c0 : List Bool) (n : Nat) : List Bool := Z0 c0 ++ tr n

theorem take_zz (c0 : List Bool) (n : Nat) : Found.Pnp2394.takeR (zz c0 n) = some c0 := by
  show Found.Pnp2394.takeR (Z0 c0 ++ tr n) = some c0
  rw [z0_app]
  exact Found.Pnp2394.take_enc c0 (tr n)

theorem len_zz (c0 : List Bool) (n : Nat) : (zz c0 n).length = 2 * c0.length + 1 + n := by
  show (Z0 c0 ++ tr n).length = _
  rw [Found.Pnp2398.len_appG, Found.Pnp2417.len_Z0, tr_len]

theorem zz_succ (c0 : List Bool) (n : Nat) : zz c0 n ++ [true] = zz c0 (n + 1) := by
  show (Z0 c0 ++ tr n) ++ [true] = Z0 c0 ++ tr (n + 1)
  rw [bassoc]
  have e : tr n ++ [true] = tr (n + 1) := by
    rw [Found.Pnp2412.tr_cons n [], Found.Pnp2360.app_nil2]
    rfl
  rw [e]

theorem end_false (k : Nat) (z c : List Bool) (ht : Found.Pnp2394.takeR z = some c) (hl : z.length < 2 ^ (Rof k c)) :
    endB k z = false := by
  show (match Found.Pnp2394.takeR z with
    | none => false
    | some c => Nat.ble 1 (Found.Pnp2408.halfIt (Rof k c) z.length)) = false
  rw [ht]
  show Nat.ble 1 (Found.Pnp2408.halfIt (Rof k c) z.length) = false
  cases h : Nat.ble 1 (Found.Pnp2408.halfIt (Rof k c) z.length) with
  | false => rfl
  | true =>
    have a := (Found.Pnp2408.pow_half (Rof k c) z.length).2 (Found.Pnp2367.ble_le _ _ h)
    exact absurd (Nat.lt_of_le_of_lt a hl) (Nat.lt_irrefl _)

theorem end_true (k : Nat) (z c : List Bool) (ht : Found.Pnp2394.takeR z = some c) (hl : 2 ^ (Rof k c) <= z.length) :
    endB k z = true := by
  show (match Found.Pnp2394.takeR z with
    | none => false
    | some c => Nat.ble 1 (Found.Pnp2408.halfIt (Rof k c) z.length)) = true
  rw [ht]
  exact Found.Pnp2404.le_ble _ _ ((Found.Pnp2408.pow_half (Rof k c) z.length).1 hl)

theorem uR_false (k : Nat) (z w' : List Bool) (hb : Nat.ble w'.length (1 * z.length ^ (k + 1)) = false) :
    uR k z w' = false := by
  show (match Nat.ble w'.length (1 * z.length ^ (k + 1)) with
    | false => false
    | true => match Found.Pnp2394.takeR z with
      | none => false
      | some c => match Found.Pnp2387.codeR c with
        | none => false
        | some (p, _) => Found.Pnp2370.vOut p (enc (z ++ [true]) (Found.Pnp2376.splitE w').1)
            (Found.Pnp2372.nrm (Found.Pnp2376.splitE w').2)) = false
  rw [hb]

theorem aG_pos (k : Nat) : 1 <= aG k := by
  have g : 1 <= GK k := Nat.le_trans (Found.Pnp2367.ble_le 1 26 rfl) (Nat.le_trans (Nat.le_add_right 26 1)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_add_right _ _))))
  have p : 1 <= 2 ^ (k + 3) := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (Found.Pnp2419.lt_pow2 (k + 3))
  exact Nat.mul_le_mul (Nat.mul_le_mul g p) p

theorem pw_big (k n : Nat) : 1 * n ^ (k + 1 + 1) <= bG (k + 1) n := by
  rw [Found.Pnp2403.one_mul']
  show n ^ (k + 1 + 1) <= aG (k + 1) * n ^ (k + 1 + 4) + cG (k + 1)
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  refine Nat.le_trans ?_ (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.mul_le_mul_right _ (aG_pos (k + 1))))
  cases n with
  | zero => exact Nat.le_of_eq rfl
  | succ m => exact Found.Pnp2425.pow_up (m + 1) (k + 1 + 1) (Nat.succ_le_succ (Nat.zero_le m)) 3

theorem bool_iff (a b : Bool) (h : a = true <-> b = true) : a = b := by
  cases a with
  | true => exact (h.1 rfl).symm
  | false =>
    cases b with
    | false => rfl
    | true => exact h.2 rfl

theorem lg_uR (k : Nat) (z : List Bool) (he : endB (k + 1) z = false) :
    LG (k + 1) z = true <-> Exists fun w' : List Bool => w'.length <= 1 * z.length ^ (k + 1 + 1) /\ uR (k + 1) z w' = true := by
  have ev : forall w, vG (k + 1) z w = uR (k + 1) z w := by
    intro w
    show (match endB (k + 1) z with
      | true => (match Found.Pnp2394.takeR z with
        | some c => !scanB (k + 1) (Z0 c) 0 (Ef (Bv (k + 1) (Z0 c)))
        | none => false)
      | false => uR (k + 1) z w) = _
    rw [he]
  refine (lg_iff (k + 1) z).trans ⟨fun ⟨w, _, hv⟩ => ?_, fun ⟨w, hl, hu⟩ => ?_⟩
  · rw [vg_enc, ev] at hv
    cases hb : Nat.ble w.length (1 * z.length ^ (k + 1 + 1)) with
    | true => exact ⟨w, Found.Pnp2367.ble_le _ _ hb, hv⟩
    | false =>
      rw [uR_false (k + 1) z w hb] at hv
      cases hv
  · refine ⟨w, Nat.le_trans hl (pw_big k z.length), ?_⟩
    rw [vg_enc, ev]
    exact hu

theorem lg_end (k : Nat) (z c : List Bool) (he : endB (k + 1) z = true) (ht : Found.Pnp2394.takeR z = some c) :
    LG (k + 1) z = !scanB (k + 1) (Z0 c) 0 (Ef (Bv (k + 1) (Z0 c))) := by
  have ev : forall w, vG (k + 1) z w = !scanB (k + 1) (Z0 c) 0 (Ef (Bv (k + 1) (Z0 c))) := by
    intro w
    show (match endB (k + 1) z with
      | true => (match Found.Pnp2394.takeR z with
        | some c => !scanB (k + 1) (Z0 c) 0 (Ef (Bv (k + 1) (Z0 c)))
        | none => false)
      | false => uR (k + 1) z w) = _
    rw [he, ht]
  refine bool_iff _ _ ((lg_iff (k + 1) z).trans ⟨fun ⟨w, _, hv⟩ => ?_, fun h => ⟨[], Nat.zero_le _, ?_⟩⟩)
  · rw [vg_enc, ev] at hv
    exact hv
  · rw [vg_enc, ev]
    exact h

theorem lin1 (L n : Nat) : L <= 2 * L + 1 + n := Nat.le.intro (show L + (L + 1 + n) = 2 * L + 1 + n by lib_nat)

theorem lin2 (L n : Nat) : 1 <= 2 * L + 1 + n := Nat.le.intro (show 1 + (2 * L + n) = 2 * L + 1 + n by lib_nat)

section
variable (k a c : Nat) (V : List Bool -> Bool) (D : List Ins)
  (hD : forall x w, w.length <= pw a c (k + 1) x.length -> Exists fun N => Exists fun y => N <= pw a c (k + 1) x.length /\
      Found.Pnp21.Runs D N 0 (Found.Pnp59.inpR (enc x w)) D.length y /\
      Found.Pnp68.Inside D N (Found.Pnp20.Cfg.mk 0 (Found.Pnp59.inpR (enc x w))) /\
      Found.Owf4.outBit (y 16) = V (enc x w))
  (hiff : forall x, LG (k + 1) x = true <->
      Exists fun w : List Bool => w.length <= pw a c (k + 1) x.length /\ V (enc x w) = true)

def c0 : List Bool := Found.Pnp238.unC (hP a (k + 1) c D).length ++
  (Found.Pnp238.encP (hP a (k + 1) c D) ++ tr (KR a c k * 3 ^ (k + 1)))

theorem c0_code : Found.Pnp2387.codeR (c0 k a c D) = some (hP a (k + 1) c D, tr (KR a c k * 3 ^ (k + 1))) :=
  Found.Pnp2387.code_enc _ _ (h_wf a (k + 1) c D)

theorem c0_len : KR a c k * 3 ^ (k + 1) <= (c0 k a c D).length := by
  show _ <= (Found.Pnp238.unC (hP a (k + 1) c D).length ++
    (Found.Pnp238.encP (hP a (k + 1) c D) ++ tr (KR a c k * 3 ^ (k + 1)))).length
  rw [Found.Pnp2398.len_appG, Found.Pnp2398.len_appG, tr_len]
  exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)

include hD hiff

theorem step (n : Nat) (hl : (zz (c0 k a c D) n).length < 2 ^ (Rof (k + 1) (c0 k a c D))) :
    LG (k + 1) (zz (c0 k a c D) n) = true <-> LG (k + 1) (zz (c0 k a c D) (n + 1)) = true := by
  have he := end_false (k + 1) _ _ (take_zz (c0 k a c D) n) hl
  have hz : KR a c k * 3 ^ (k + 1) <= (zz (c0 k a c D) n).length := by
    rw [len_zz]
    exact Nat.le_trans (c0_len k a c D) (lin1 (c0 k a c D).length n)
  have h1 : 1 <= (zz (c0 k a c D) n).length := by
    rw [len_zz]
    exact lin2 (c0 k a c D).length n
  refine (lg_uR k _ he).trans ((Found.Pnp2432.faith k a c V D hD _ (c0 k a c D) _ (take_zz (c0 k a c D) n)
    (c0_code k a c D) hz h1).trans ?_)
  rw [zz_succ]
  exact (hiff _).symm

theorem chain (N : Nat) (hN : (Z0 (c0 k a c D)).length + N = 2 ^ (Rof (k + 1) (c0 k a c D))) :
    forall n, n <= N -> (LG (k + 1) (zz (c0 k a c D) 0) = true <-> LG (k + 1) (zz (c0 k a c D) n) = true)
  | 0, _ => Iff.rfl
  | n + 1, h => by
    refine (chain N hN n (Nat.le_trans (Nat.le_succ n) h)).trans (step k a c V D hD hiff n ?_)
    have e : (zz (c0 k a c D) n).length = (Z0 (c0 k a c D)).length + n := by
      rw [len_zz, Found.Pnp2417.len_Z0]
    rw [e, ← hN]
    exact Nat.add_lt_add_left (Nat.lt_of_succ_le h) _

theorem no_nts : False := by
  have hR : (Z0 (c0 k a c D)).length < 2 ^ (Rof (k + 1) (c0 k a c D)) := by
    rw [Found.Pnp2417.len_Z0]
    refine Nat.lt_of_le_of_lt ?_ (Found.Pnp2419.lt_pow2 _)
    show 2 * (c0 k a c D).length + 1 <= 2 * (c0 k a c D).length + 1 +
      1 * (2 * (c0 k a c D).length + 1) ^ (k + 1 + 1) + 2
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  obtain ⟨N, hN⟩ := Found.Pnp2413.le_split _ _ (Nat.le_of_lt hR)
  have hN' : (Z0 (c0 k a c D)).length + N = 2 ^ (Rof (k + 1) (c0 k a c D)) := by
    rw [hN, Nat.add_comm]
  have ch := chain k a c V D hD hiff N hN' N (Nat.le_refl N)
  have hend : endB (k + 1) (zz (c0 k a c D) N) = true := by
    refine end_true (k + 1) _ _ (take_zz (c0 k a c D) N) ?_
    rw [len_zz, ← Found.Pnp2417.len_Z0, hN']
    exact Nat.le_refl _
  have le := lg_end k _ _ hend (take_zz (c0 k a c D) N)
  have z00 : zz (c0 k a c D) 0 = Z0 (c0 k a c D) := Found.Pnp2360.app_nil2 _
  have he0 : endB (k + 1) (Z0 (c0 k a c D)) = false := by
    have t := take_zz (c0 k a c D) 0
    rw [z00] at t
    exact end_false (k + 1) _ _ t hR
  have st : LG (k + 1) (Z0 (c0 k a c D)) = true <->
      scanB (k + 1) (Z0 (c0 k a c D)) 0 (Ef (Bv (k + 1) (Z0 (c0 k a c D)))) = true :=
    (lg_uR k _ he0).trans (Found.Pnp2416.scan_iff (k + 1) _ _ _ (Found.Pnp2417.Ef_pow _)).symm
  rw [z00] at ch
  rw [le] at ch
  cases hs : scanB (k + 1) (Z0 (c0 k a c D)) 0 (Ef (Bv (k + 1) (Z0 (c0 k a c D)))) with
  | true =>
    rw [hs] at ch
    have := ch.1 (st.2 hs)
    cases this
  | false =>
    rw [hs] at ch st
    have := st.1 (ch.2 rfl)
    cases this

end

theorem cook_hier (k : Nat) : CookHierS (k + 1) 4 := by
  refine ⟨LG (k + 1), g_nts (k + 1), fun ⟨a, c, V, D, hD, hiff⟩ => ?_⟩
  exact no_nts k a c V D hD hiff

end Found.Pnp2433

#print axioms Found.Pnp2433.bassoc
#print axioms Found.Pnp2433.bapp
#print axioms Found.Pnp2433.z0_app
#print axioms Found.Pnp2433.take_zz
#print axioms Found.Pnp2433.len_zz
#print axioms Found.Pnp2433.zz_succ
#print axioms Found.Pnp2433.end_false
#print axioms Found.Pnp2433.end_true
#print axioms Found.Pnp2433.uR_false
#print axioms Found.Pnp2433.aG_pos
#print axioms Found.Pnp2433.pw_big
#print axioms Found.Pnp2433.bool_iff
#print axioms Found.Pnp2433.lg_uR
#print axioms Found.Pnp2433.lg_end
#print axioms Found.Pnp2433.lin1
#print axioms Found.Pnp2433.lin2
#print axioms Found.Pnp2433.c0_code
#print axioms Found.Pnp2433.c0_len
#print axioms Found.Pnp2433.step
#print axioms Found.Pnp2433.chain
#print axioms Found.Pnp2433.no_nts
#print axioms Found.Pnp2433.cook_hier

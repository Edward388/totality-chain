/-
  T330 piece 3223. found/Pnp3223 -- H67 route (i), MagU piece MU3c-28b-6r15d: the hypotheses hy and hE from the state
  shape alone. In a state with SShP the stored count-and-points value yaS is decoded from a piece of the state
  (pt_dec, Pnp3077), so its code has length at most |s| and its count is at most |s| (hy_full). The environment of the
  round output then has code length at most envF |s| := 2|s| + 2(|s|(2(73|s| + 12) + 2) + 2) + 6, using the candidate
  bounds hK_shP (Pnp3217) and hpb_full (Pnp3222) (hE_full). These are the hypotheses hy and hE of cf_loopG5 (Pnp3213)
  with QM := x.
    * ya_code_shP, hy_full, envF, hE_full.
  CIC dependence: none.
-/
import found.Pnp3222
import found.Pnp3090
namespace Found.Pnp3223
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2963 (V)
open Found.Pnp2965 (cV NIL)
open Found.Pnp2968
open Found.Pnp3028 (CT)
open Found.Pnp3049 (cons_len)
open Found.Pnp3067 (ptOf)
open Found.Pnp3077 (yaS)
open Found.Pnp3078 (xsS c0S ysS)
open Found.Pnp3102 (usOf2)
open Found.Pnp3108 (ptL)
open Found.Pnp3192 (TP)
open Found.Pnp3208 (SShP)

theorem ptOf_le (s : List Bool) : (ptOf s).length <= s.length :=
  Nat.le_trans (Found.Pnp2186.len_fET _) (Nat.le_trans (Found.Pnp2182.len_sET _) (Found.Pnp2186.len_fET _))

/-- **the stored value of a state with SShP has a code at most |s| long.** -/
theorem ya_code_shP (s : List Bool) (h : SShP s) : (cV (vc (CT TP) (yaS TP s))).length <= s.length :=
  match h with
  | ⟨_, _, _, _, _, _, _, _, _, Bd, _, _, _, _, _, hinv⟩ => by
    rw [← Found.Pnp3077.pt_dec Bd _ _ _ s hinv]; exact ptOf_le s

theorem n_le_code (n : Nat) : n <= (cV (vcN n)).length := by
  rw [Found.Pnp2999.cvN_len]
  have e : 6 * n + 2 = n + (5 * n + 2) := by lib_nat
  rw [e]; exact Nat.le_add_right _ _

/-- **the hypothesis hy of cf_loopG5 with QW at least x and QM := x.** -/
theorem hy_full (s : List Bool) (h : SShP s) :
    (cV (vc (CT TP) (yaS TP s))).length <= s.length /\ Nat.le (yaS TP s).1 s.length := by
  refine And.intro (ya_code_shP s h) ?_
  have h1 : Nat.le (yaS TP s).1 (cV (vc (CT TP) (yaS TP s))).length := by
    show Nat.le _ (cV (.cons (vcN (yaS TP s).1) (vc TP (yaS TP s).2))).length
    rw [cons_len]
    exact Nat.le_trans (n_le_code _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ 2)
      (Nat.le_add_right _ _)))
  exact Nat.le_trans h1 (ya_code_shP s h)

/-- the environment bound. -/
def envF (L : Nat) : Nat := 2 * L + 2 * (L * (2 * (36 * L + 6 + (37 * L + 6)) + 2) + 2) + 6

/-- **the hypothesis hE of cf_loopG5 from the state shape.** -/
theorem hE_full (qf : List Bool -> List Bool) (s : List Bool) (h : SShP s) :
    (cV (envCode (Env.cons (t := CT TP) (yaS TP s)
      (Env.cons (t := .list (.prod (.list .bool) TP)) (usOf2 qf (ptL (P := .list .bool) (fun z => z)) (c0S s) (xsS s) (ysS s)) Env.nil)))).length
      <= envF s.length := by
  have hA := ya_code_shP s h
  have hB : (cV (vcL (vc (.prod (.list .bool) TP)) (usOf2 qf (ptL (P := .list .bool) (fun z => z)) (c0S s) (xsS s) (ysS s)))).length <=
      s.length * (2 * (36 * s.length + 6 + (37 * s.length + 6)) + 2) + 2 :=
    Nat.le_trans (Found.Pnp3090.vcL_le _ (36 * s.length + 6 + (37 * s.length + 6)) _ (fun p hp =>
        have hq := Found.Pnp3222.hpb_full qf s h p hp
        Found.Pnp3090.pair_leP s.length (37 * s.length + 6) p hq.1 hq.2))
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Found.Pnp3217.hK_shP qf _ s h)) 2)
  show (enc (cV (vc (CT TP) (yaS TP s))) (enc (cV (vcL (vc (.prod (.list .bool) TP))
    (usOf2 qf (ptL (P := .list .bool) (fun z => z)) (c0S s) (xsS s) (ysS s)))) NIL)).length <= _
  rw [Found.Owf140.enc_len, Found.Owf140.enc_len]
  exact Found.Pnp3090.ar3 _ _ _ _ hA hB

end Found.Pnp3223

#print axioms Found.Pnp3223.ptOf_le
#print axioms Found.Pnp3223.ya_code_shP
#print axioms Found.Pnp3223.n_le_code
#print axioms Found.Pnp3223.hy_full
#print axioms Found.Pnp3223.hE_full

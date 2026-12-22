/-
  T330 piece 2382. found/Pnp2382 -- a bounded unary field against a stored bound (cell 3, step (S0')).

  untP A B M T U xL (19 instructions): COPY M -> T, U (Pnp78), MVALL U -> M, then untL A B T xL (Pnp2381). With
  M = 1^m and T, U empty, the copy puts 1^m in T and restores M, and the loop copies one unary field of A to B when
  it is at most m; otherwise, or when A holds no field, the run goes to the exit 12 + xL. unt_run: the state after
  the prelude and the outcome of the loop (UntOut of Pnp2381) from there.
    * untP, unt_pre, unt_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2381
import lib.Semi

namespace Found.Pnp2382

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (shift Frag Runs runs_seq)
open Found.Pnp23 (tr tr_len revApp_tr)
open Found.Pnp78 (copyP)
open Found.Pnp238 (unC)
open Found.Pnp2342 (frag_mid)
open Found.Pnp2343 (mvallP)
open Found.Pnp2347 (frag_pre)
open Found.Pnp2360 (app_nil2)
open Found.Pnp2377 (mv_step)
open Found.Pnp2380 (readU)
open Found.Pnp2381 (untL UntOut untl_run)

def untP (A B M T U xL : Nat) : List Ins :=
  copyP M T U ++ ((mvallP U M).map (shift 7) ++ ((untL A B T xL).map (shift 12) ++ []))

/-- After the copy prelude: T = 1^m, M = 1^m, U empty, the rest kept. -/
theorem unt_pre (prog : List Ins) (o A B M T U xL : Nat) (hf : Frag prog o (untP A B M T U xL))
    (hMT : Nat.beq M T = false) (hMU : Nat.beq M U = false) (hTU : Nat.beq T U = false)
    (hUM : Nat.beq U M = false) (hTM : Nat.beq T M = false)
    (m N o0 : Nat) (x0 x : Nat -> List Bool) (h : Runs prog N o0 x0 o x)
    (hM : x M = tr m) (hT : x T = []) (hU : x U = []) :
    Exists fun y => Runs prog (N + (4 * m + 1) + (3 * m + 1)) o0 x0 (o + 12) y /\ y M = tr m /\ y T = tr m /\
      y U = [] /\ (forall i, Nat.beq i M = false -> Nat.beq i T = false -> Nat.beq i U = false -> y i = x i) := by
  have hf1 : Frag prog o (copyP M T U) := frag_pre prog o _ _ hf
  have hf2 : Frag prog (o + 7) (mvallP U M) := frag_mid prog o (copyP M T U) (mvallP U M) _ hf
  have s1 := Found.Pnp2349.copy_after prog N o0 x0 o x h M T U hf1 hMT hMU hTU
  rw [hM, tr_len, hT, hU, revApp_tr, app_nil2] at s1
  obtain ⟨y, r2, a2U, a2M, f2⟩ := mv_step prog _ o0 x0 (o + 7) _ s1 U M hf2 hUM
  have eU : upd (upd (upd x M []) T (tr m)) U (tr m) U = tr m := upd_same _ _ _
  have eM : upd (upd (upd x M []) T (tr m)) U (tr m) M = [] := by
    rw [upd_other _ U M _ hMU, upd_other _ T M _ hMT, upd_same]
  rw [eU, tr_len] at r2
  rw [eU, eM, revApp_tr, app_nil2] at a2M
  refine Exists.intro y (And.intro r2 (And.intro a2M (And.intro ?_ (And.intro a2U ?_))))
  · rw [f2 T hTU hTM, upd_other _ U T _ hTU, upd_same]
  · intro i a b c
    rw [f2 i c a, upd_other _ U i _ c, upd_other _ T i _ b, upd_other _ M i _ a]


theorem unt_run (prog : List Ins) (o A B M T U xL : Nat) (hf : Frag prog o (untP A B M T U xL))
    (hMT : Nat.beq M T = false) (hMU : Nat.beq M U = false) (hTU : Nat.beq T U = false)
    (hUM : Nat.beq U M = false) (hTM : Nat.beq T M = false)
    (hAB : Nat.beq A B = false) (hBA : Nat.beq B A = false) (hAT : Nat.beq A T = false) (hTA : Nat.beq T A = false)
    (hBT : Nat.beq B T = false) (hTB : Nat.beq T B = false) (hAM : Nat.beq A M = false) (hAU : Nat.beq A U = false)
    (hBM : Nat.beq B M = false) (hBU : Nat.beq B U = false)
    (m N o0 : Nat) (x0 x : Nat -> List Bool) (h : Runs prog N o0 x0 o x)
    (hM : x M = tr m) (hT : x T = []) (hU : x U = []) :
    Exists fun y => y M = tr m /\ y U = [] /\ y A = x A /\ y B = x B /\
      (forall i, Nat.beq i M = false -> Nat.beq i T = false -> Nat.beq i U = false -> y i = x i) /\
      UntOut prog o0 x0 (N + (4 * m + 1) + (3 * m + 1)) (o + 12) xL A B T (x A).length m y (readU (x A)) := by
  have hfl : Frag prog (o + 12) (untL A B T xL) :=
    frag_mid prog o (copyP M T U ++ (mvallP U M).map (shift 7)) (untL A B T xL) _ hf
  obtain ⟨y, r1, a1M, a1T, a1U, f1⟩ := unt_pre prog o A B M T U xL hf hMT hMU hTU hUM hTM m N o0 x0 x h hM hT hU
  have yA : y A = x A := f1 A hAM hAT hAU
  have yB : y B = x B := f1 B hBM hBT hBU
  refine Exists.intro y (And.intro a1M (And.intro a1U (And.intro yA (And.intro yB (And.intro f1 ?_)))))
  have u := untl_run prog (o + 12) A B T xL hfl hAB hBA hAT hTA hBT hTB (x A) m _ o0 x0 y r1 yA a1T
  exact u

end Found.Pnp2382

#print axioms Found.Pnp2382.unt_pre
#print axioms Found.Pnp2382.unt_run

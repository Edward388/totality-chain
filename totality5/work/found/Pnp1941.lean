/-
  T330 piece 1941. found/Pnp1941 -- the cover loop layout CovLoopAt (Pnp1462) from one instruction list
  (route (a)-2, concrete checker H10-j): pop of the count, clear, one field read, the item covering list of
  Pnp1940, the push, the advance AdvAt (layout Pnp1927) and the jump back; all claim pointer lists have one
  length P.

  CovLoopAtL, CovLoopAtL_len, CovLoopAt_of_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1940
import found.Pnp1462
import found.Pnp1927
import lib.Semi

namespace Found.Pnp1941

set_option autoImplicit false

open Found.Pnp774 (IIns)
open Found.Pnp1921 (CodeAt)

/-- The cover loop as one list; the end of the item check is o + 2 + 25 * 1 + 239 + (P + 272) * m. -/
def CovLoopAtL (o k Rc R4 R5 R6 PJs nJs Qs Cnt Ex Nn P m : Nat) (ps : Nat -> List Bool) : List IIns :=
  (.base (.pop (Rc + 28) Ex (o + 1) (o + 1))) ::
    (Found.Pnp1922.ClrAtL (o + 1) (Rc + 23) (o + 2) ++
    (Found.Pnp1929.FldsAtL (o + 2) k (Rc + 13) (fun _ => Rc + 23) 1 ++
    (Found.Pnp1940.ItemCovAtL (o + 2 + 25 * 1) k Rc R4 R5 R6 PJs nJs Qs Cnt Nn P m ps ++
    ((.base (.push (Rc + 24) true)) ::
    (Found.Pnp1927.AdvAtL ((o + 2 + 25 * 1 + 239 + (P + 272) * m) + 1) (Rc + 24) (Rc + 25) (Rc + 26) (Rc + 16) (Rc + 27) ++
    [(.base (.jmp o))])))))

theorem len_cons (x : IIns) (L : List IIns) : (x :: L).length = L.length + 1 := rfl

theorem len_ClrAt (o a e : Nat) : (Found.Pnp1922.ClrAtL o a e).length = 1 := rfl

theorem len_AdvAt (o j W W2 p t : Nat) : (Found.Pnp1927.AdvAtL o j W W2 p t).length = 15 := rfl

theorem len_jmp (o : Nat) : ([(.base (.jmp o))] : List IIns).length = 1 := rfl

theorem CovLoopAtL_len (o k Rc R4 R5 R6 PJs nJs Qs Cnt Ex Nn P m : Nat) (ps : Nat -> List Bool)
    (hP : forall d, (ps d).length = P) :
    (CovLoopAtL o k Rc R4 R5 R6 PJs nJs Qs Cnt Ex Nn P m ps).length = 1 + 1 + 25 * 1 + (239 + (P + 272) * m) + 1 + 15 + 1 := by
  unfold CovLoopAtL
  rewrite [len_cons, Found.Pnp668.len_app, len_ClrAt, Found.Pnp668.len_app, Found.Pnp1929.FldsAtL_len,
    Found.Pnp668.len_app, Found.Pnp1940.ItemCovAtL_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP, len_cons,
    Found.Pnp668.len_app, len_AdvAt, len_jmp]
  lib_nat

theorem CovLoopAt_of_code (q : List IIns) (o k Rc R4 R5 R6 PJs nJs Qs Cnt Ex Nn P m : Nat) (ps : Nat -> List Bool)
    (hP : forall d, (ps d).length = P) (h : CodeAt q o (CovLoopAtL o k Rc R4 R5 R6 PJs nJs Qs Cnt Ex Nn P m ps)) :
    Found.Pnp1462.CovLoopAt q o k Rc R4 R5 R6 PJs nJs Qs Cnt Ex Nn (o + 1) (o + 2) (o + 2 + 25 * 1 + 239 + (P + 272) * m)
      (fun d => (o + 2 + 25 * 1) + 239 + (P + 272) * d) ps
      (fun d j => Found.Pnp1940.labC P ((o + 2 + 25 * 1) + 239 + (P + 272) * d) j) m
      (fun i => Found.Pnp1933.nthN [(o + 2 + 25 * 1) + 12, (o + 2 + 25 * 1) + 13, (o + 2 + 25 * 1) + 14, (o + 2 + 25 * 1) + 26, (o + 2 + 25 * 1) + 132, (o + 2 + 25 * 1) + 238, (o + 2 + 25 * 1) + 38, (o + 2 + 25 * 1) + 50, (o + 2 + 25 * 1) + 51, (o + 2 + 25 * 1) + 52, (o + 2 + 25 * 1) + 89, (o + 2 + 25 * 1) + 101, (o + 2 + 25 * 1) + 108, (o + 2 + 25 * 1) + 109, (o + 2 + 25 * 1) + 110, (o + 2 + 25 * 1) + 127, (o + 2 + 25 * 1) + 128, (o + 2 + 25 * 1) + 129, (o + 2 + 25 * 1) + 130, (o + 2 + 25 * 1) + 131, (o + 2 + 25 * 1) + 144, (o + 2 + 25 * 1) + 156, (o + 2 + 25 * 1) + 157, (o + 2 + 25 * 1) + 158, (o + 2 + 25 * 1) + 195, (o + 2 + 25 * 1) + 207, (o + 2 + 25 * 1) + 214, (o + 2 + 25 * 1) + 215, (o + 2 + 25 * 1) + 216, (o + 2 + 25 * 1) + 233, (o + 2 + 25 * 1) + 234, (o + 2 + 25 * 1) + 235, (o + 2 + 25 * 1) + 236, (o + 2 + 25 * 1) + 237] i) := by
  have s0 := Found.Pnp1929.code_cons q o _ _ h
  have s1 := Found.Pnp1929.code_app q (o + 1) _ _ s0.2
  have r2 := Found.Pnp1929.code_eq q _ (o + 2) _ rfl s1.2
  have s2 := Found.Pnp1929.code_app q (o + 2) _ _ r2
  have r3 := Found.Pnp1929.code_eq q _ (o + 2 + 25 * 1) _ (by rewrite [Found.Pnp1929.FldsAtL_len]; rfl) s2.2
  have s3 := Found.Pnp1929.code_app q (o + 2 + 25 * 1) _ _ r3
  have r4 := Found.Pnp1929.code_eq q _ (o + 2 + 25 * 1 + 239 + (P + 272) * m) _
    (by rewrite [Found.Pnp1940.ItemCovAtL_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP]; exact (Nat.add_assoc _ _ _).symm) s3.2
  have s4 := Found.Pnp1929.code_cons q (o + 2 + 25 * 1 + 239 + (P + 272) * m) _ _ r4
  have s5 := Found.Pnp1929.code_app q ((o + 2 + 25 * 1 + 239 + (P + 272) * m) + 1) _ _ s4.2
  have r6 := Found.Pnp1929.code_eq q _ ((o + 2 + 25 * 1 + 239 + (P + 272) * m) + 1 + 15) _ rfl s5.2
  have s6 := Found.Pnp1929.code_cons q ((o + 2 + 25 * 1 + 239 + (P + 272) * m) + 1 + 15) _ _ r6
  exact ⟨s0.1, Found.Pnp1922.ClrAt_of_code q (o + 1) (Rc + 23) (o + 2) s1.1,
    Found.Pnp1929.FldsAt_of_code q (o + 2) k (Rc + 13) (fun _ => Rc + 23) 1 s2.1,
    Found.Pnp1940.ItemCovAt_of_code q (o + 2 + 25 * 1) k Rc R4 R5 R6 PJs nJs Qs Cnt Nn P m ps hP s3.1, rfl, s4.1,
    Found.Pnp1927.AdvAt_of_code q ((o + 2 + 25 * 1 + 239 + (P + 272) * m) + 1) (Rc + 24) (Rc + 25) (Rc + 26) (Rc + 16) (Rc + 27) s5.1, s6.1⟩

end Found.Pnp1941

#print axioms Found.Pnp1941.CovLoopAtL
#print axioms Found.Pnp1941.len_cons
#print axioms Found.Pnp1941.len_ClrAt
#print axioms Found.Pnp1941.len_AdvAt
#print axioms Found.Pnp1941.len_jmp
#print axioms Found.Pnp1941.CovLoopAtL_len
#print axioms Found.Pnp1941.CovLoopAt_of_code

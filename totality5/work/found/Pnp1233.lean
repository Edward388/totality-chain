/-
  T330 piece 1233. found/Pnp1233 -- the PPST segregator theorem (route (a)-2, step (vii) closed,
  PNP_MAP note 91 progress 24: Paul, Pippenger, Szemeredi and Trotter, Theorem 2.1, in the form used by
  the simulation: for every number r of pages and every q there is N0 such that every graph on
  the vertices below N >= N0 made of at most r pages without crossing edges (Pnp762.Page; the block
  graph of a k-register program is such a graph with 2k pages, Pnp762.predsR_page) has a set J with
  at most N/q vertices below N such that every vertex below N has at most N/q predecessors in G - J
  (ppst_seg). The proof runs the PPST argument with K + 2 = 2q(r+1) + 2 levels of halving blocks,
  in-degree threshold k = 8q(r+1), and the tower of Pnp1232; no Nat division is used).

  e_sm, pw_pw, e_a, e_b, e_c, e_d, e_t, e_g, e_ab, e_dm, e_two2, e_21, one4, two_le, ppst_segN, ppst_seg.
    * pw_pw, ppst_seg.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1232
import found.Pnp101
import found.Pnp1129
import lib.Semi

namespace Found.Pnp1233

open Found.Pnp1179 (pw pw_add pw_pos pw_mono)
open Found.Pnp1223 (Pre cntB)
open Found.Pnp1224 (blockL)
open Found.Pnp1230 (sh sh_mono blockL_sh sh_bound)
open Found.Pnp1231 (sh_le sh_mul pw_base bits pw_lt pw_le_inv e_pw2)
open Found.Pnp1232 (gT gL EL EL_add nest_E g_step g_pos)
open Found.Pnp762 (Page)

theorem e_sm (s m : Nat) : s + s * m = s * (m + 1) := by lib_nat

theorem pw_pw (s : Nat) : forall m, pw (pw 2 s) m = pw 2 (s * m)
  | 0 => rfl
  | m + 1 => by
    show pw 2 s * pw (pw 2 s) m = pw 2 (s * (m + 1))
    rw [pw_pw s m, pw_add, e_sm]

theorem e_a (q R a : Nat) : 2 * q * R * a = (2 * q * a) * R := by lib_nat
theorem e_b (q R b : Nat) : 8 * q * R * b = (2 * q * b) * (4 * R) := by lib_nat
theorem e_c (R N : Nat) : R * (2 * (N + N)) = N * (4 * R) := by lib_nat
theorem e_d (k d c G M : Nat) : (k + 1) * (d * c) = d * ((k + 1) * c) /\ d * (G * (M + M)) = G * (2 * (d * M)) := by
  constructor <;> lib_nat
theorem e_t (w x E : Nat) : 2 * (pw 2 w * (pw 2 x * pw 2 E)) = pw 2 (w + x + E + 1) := by
  rw [<- pw_add, <- pw_add, <- pw_add]
  show 2 * (pw 2 w * (pw 2 x * pw 2 E)) = pw 2 w * pw 2 x * pw 2 E * (2 * 1)
  lib_nat
theorem e_g (s P w E : Nat) : w + s * (P + 1) + E + 1 = s * (P + 1) + w + 1 + E := by lib_nat
theorem e_ab (q a b : Nat) : 2 * (q * (a + b)) = 2 * q * a + 2 * q * b := by lib_nat
theorem e_dm (d S : Nat) : d * (S + 1) = d * S + d := by lib_nat
theorem e_two2 (x : Nat) : x * 2 = 2 * x := by lib_nat

theorem e_21 (x : Nat) : 2 * x = pw 2 1 * x := by
  show 2 * x = 2 * 1 * x
  lib_nat

theorem one4 (R : Nat) (hR : 1 <= R) : 1 <= 4 * R := by
  have e4 : 4 * R = R + 3 * R := by lib_nat
  rw [e4]; exact Nat.le_trans hR (Nat.le_add_right _ _)

theorem two_le (x y : Nat) (h : 2 * x <= 2 * y) : x <= y :=
  Found.Pnp101.cancel_r (Nat.le_succ 1) (by rw [e_two2, e_two2]; exact h)

/-- The PPST segregator theorem with its explicit threshold. -/
theorem ppst_segN (r q N : Nat) (hN : pw 2 (gT (8 * q * (r + 1) + 1) q (2 * q * (r + 1) + 1)) <= N)
    (G : List (Nat -> Option Nat)) (hG : G.length <= r) (hP : forall pg, pg ∈ G -> Page pg) :
      Exists fun J : Nat -> Bool => q * cntB J N <= N /\
        forall v, v < N -> Exists fun L : List Nat => q * L.length <= N /\ forall u, Pre G J u v -> u ∈ L := by
  let R := r + 1
  let K := 2 * q * R
  let k := 8 * q * R
  let s := k + 1
  let w := q
  have hs : 1 <= s := Nat.succ_le_succ (Nat.zero_le k)
  have hN1 : 1 <= N := Nat.le_trans (pw_pos 2 (Nat.le_succ 1) _) hN
  obtain ⟨t, ht1, ht2⟩ := bits N hN1
  have ht : gT s w (K + 1) <= t := pw_le_inv _ _ (Nat.le_trans hN ht1)
  let E := EL s w K t
  have hR : 1 <= R := Nat.succ_le_succ (Nat.zero_le r)
  have hGR : G.length <= R := Nat.le_succ_of_le hG
  obtain ⟨l, hl, J, a, b, c, h1, h2, h3, h4, h5⟩ := Found.Pnp1229.segregator G hP N K k
    (fun l => sh (E l)) (fun l => pw 2 (E l)) (fun l => sh (E l) N + 1)
    (fun l u v h => nest_E s w K t hs ht l u v h) (fun l u v h => sh_mono (E l) u v h)
    (fun l X => blockL_sh N (E l) X) (fun l u hu => sh_bound (E l) N u hu)
  have hEl := EL_add s w K t hs ht l
  have hEl1 := EL_add s w K t hs ht (l + 1)
  -- 2^(E l) <= N
  have hd2 : 2 * pw 2 (E l) <= N + N := by
    refine Nat.le_trans ?_ ht2
    have hg1 : pw 2 1 <= pw 2 (gL s w K l) := by
      obtain ⟨c1, ec1⟩ := Found.Pnp1129.le_ex (g_pos s w K l hl)
      rw [ec1]; exact pw_mono 2 (Nat.le_succ 1) 1 c1
    have k1 := Nat.mul_le_mul_right (pw 2 (E l)) hg1
    rw [pw_add 2 (gL s w K l) (E l), hEl] at k1
    rw [e_21]; exact k1
  have hdN : pw 2 (E l) <= N := two_le _ _ (by rw [e_pw2 N]; exact hd2)
  -- (A) 2 q a <= N
  have hA : 2 * q * a <= N := by
    have k1 : 2 * q * R * a <= R * N :=
      Nat.le_trans (Nat.mul_le_mul_right a (Nat.le_succ _)) (Nat.le_trans h2 (Nat.mul_le_mul_right N hGR))
    rw [e_a, Nat.mul_comm R N] at k1
    exact Found.Pnp101.cancel_r hR k1
  -- (B) 2 q b <= N
  have hB : 2 * q * b <= N := by
    have dM : pw 2 (E l) * (sh (E l) N + 1) <= N + N := by
      rw [e_dm]; exact Nat.add_le_add (sh_mul (E l) N) hdN
    have k1 : (k + 1) * b <= R * (2 * (N + N)) := by
      refine Nat.le_trans (Nat.mul_le_mul_left (k + 1) h3) ?_
      rw [(e_d (k) (pw 2 (E l)) c G.length (sh (E l) N + 1)).1]
      refine Nat.le_trans (Nat.mul_le_mul_left _ h4) ?_
      rw [(e_d (k) (pw 2 (E l)) c G.length (sh (E l) N + 1)).2]
      exact Nat.mul_le_mul hGR (Nat.mul_le_mul_left 2 dM)
    have k2 : 8 * q * R * b <= N * (4 * R) := by
      rw [<- e_c]; exact Nat.le_trans (Nat.mul_le_mul_right b (Nat.le_succ _)) k1
    rw [e_b] at k2
    exact Found.Pnp101.cancel_r (one4 R hR) k2
  refine ⟨J, ?_, fun v hv => ?_⟩
  · refine Nat.le_trans (Nat.mul_le_mul_left q h1) (two_le _ _ ?_)
    rw [e_ab, e_pw2 N]
    exact Nat.add_le_add hA hB
  · obtain ⟨L, hL, hLm⟩ := h5 v hv
    refine ⟨L, ?_, hLm⟩
    have hM1 : sh (E (l + 1)) N + 1 <= pw 2 (gL s w K (l + 1)) + 1 :=
      Nat.succ_le_succ (sh_le (E (l + 1)) (gL s w K (l + 1)) N (by rw [hEl1]; exact ht1))
    have hp1 : pw (k + 1) (sh (E (l + 1)) N + 1) <= pw 2 (s * (pw 2 (gL s w K (l + 1)) + 1)) := by
      obtain ⟨c1, ec1⟩ := Found.Pnp1129.le_ex hM1
      refine Nat.le_trans (pw_mono (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) _ c1 |> fun z => by rw [<- ec1] at z; exact z) ?_
      rw [<- pw_pw]
      exact pw_base _ _ (Nat.le_of_lt (pw_lt (k + 1))) _
    have hq2 : q <= pw 2 w := Nat.le_of_lt (pw_lt q)
    have k1 : q * L.length <= pw 2 w * (pw 2 (s * (pw 2 (gL s w K (l + 1)) + 1)) * pw 2 (E l)) :=
      Nat.mul_le_mul hq2 (Nat.le_trans hL (Nat.mul_le_mul_right _ hp1))
    refine two_le _ _ (Nat.le_trans (Nat.mul_le_mul_left 2 k1) ?_)
    rw [e_t, e_g, <- g_step s w K l hl, hEl, e_pw2 N]
    exact ht2

/-- The PPST segregator theorem. -/
theorem ppst_seg (r q : Nat) : Exists fun N0 => forall N, N0 <= N ->
    forall G : List (Nat -> Option Nat), G.length <= r -> (forall pg, pg ∈ G -> Page pg) ->
      Exists fun J : Nat -> Bool => q * cntB J N <= N /\
        forall v, v < N -> Exists fun L : List Nat => q * L.length <= N /\ forall u, Pre G J u v -> u ∈ L :=
  ⟨_, fun N hN G hG hP => ppst_segN r q N hN G hG hP⟩

end Found.Pnp1233
#print axioms Found.Pnp1233.e_sm
#print axioms Found.Pnp1233.pw_pw
#print axioms Found.Pnp1233.e_a
#print axioms Found.Pnp1233.e_b
#print axioms Found.Pnp1233.e_c
#print axioms Found.Pnp1233.e_d
#print axioms Found.Pnp1233.e_t
#print axioms Found.Pnp1233.e_g
#print axioms Found.Pnp1233.e_ab
#print axioms Found.Pnp1233.e_dm
#print axioms Found.Pnp1233.e_two2
#print axioms Found.Pnp1233.e_21
#print axioms Found.Pnp1233.one4
#print axioms Found.Pnp1233.two_le
#print axioms Found.Pnp1233.ppst_segN
#print axioms Found.Pnp1233.ppst_seg

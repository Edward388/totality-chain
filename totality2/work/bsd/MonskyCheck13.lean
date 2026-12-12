/-
  bsd/MonskyCheck13.lean — T39 cycle 332 (goal G67): Monsky's 2-Selmer matrix for squarefree 2401 ≤ n ≤ 2600, by rfl.
  s₂(n) = 0 for 36 of them (rank 0, Ш[2] = 0 with Monsky's theorem, cited); the other 86 values as listed
  (monsky.py). 
-/
import bsd.MonskyCheck

namespace MonskyCheck13
open MonskyCheck

def zeroList : List Nat := [2409, 2411, 2426, 2427, 2433, 2435, 2442, 2443, 2451, 2458, 2459, 2467, 2474, 2481, 2489, 2490, 2497, 2505, 2507, 2514, 2515, 2522, 2531, 2537, 2539, 2546, 2553, 2554, 2555, 2563, 2570, 2571, 2577, 2579, 2585, 2595]
def posList : List (Nat × Nat) := [(2402, 2), (2405, 1), (2406, 1), (2407, 1), (2410, 2), (2413, 1), (2414, 1), (2415, 1), (2417, 2), (2418, 2), (2419, 2), (2422, 1), (2423, 1), (2429, 1), (2431, 1), (2434, 2), (2437, 1), (2438, 1), (2441, 2), (2445, 1), (2446, 1), (2447, 1), (2449, 2), (2453, 1), (2454, 3), (2455, 1), (2461, 1), (2462, 1), (2463, 1), (2465, 2), (2469, 1), (2470, 1), (2471, 1), (2473, 2), (2477, 1), (2478, 1), (2479, 1), (2482, 2), (2483, 2), (2485, 1), (2486, 3), (2487, 1), (2491, 2), (2494, 1), (2495, 1), (2498, 2), (2501, 3), (2503, 1), (2506, 2), (2509, 1), (2510, 1), (2513, 2), (2517, 1), (2518, 1), (2519, 1), (2521, 2), (2526, 1), (2530, 2), (2533, 3), (2534, 1), (2542, 3), (2543, 1), (2545, 2), (2549, 1), (2551, 1), (2557, 1), (2558, 1), (2559, 1), (2561, 2), (2562, 2), (2566, 1), (2567, 3), (2569, 2), (2573, 1), (2578, 2), (2581, 1), (2582, 1), (2586, 2), (2587, 2), (2589, 1), (2590, 1), (2591, 1), (2593, 2), (2594, 2), (2598, 3), (2599, 1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_zero13 : zeroList.all (fun n => Nat.beq (s2 n) 0) = true := rfl
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sel_pos13 : posList.all (fun (n, s) => Nat.beq (s2 n) s) = true := rfl

end MonskyCheck13

#print axioms MonskyCheck13.sel_zero13
#print axioms MonskyCheck13.sel_pos13

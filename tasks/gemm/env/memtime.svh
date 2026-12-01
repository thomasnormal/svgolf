// memtime.svh: the external memory's time, shared by the environments of the stream tasks (gemm's env/tb.sv, and
// gemm2's when it lands). Included INSIDE the environment module: it declares functions only.
//
// The memory is timed in picoseconds, not in the design's cycles (decided 2026-11-30): with the clock period `period`,
// beat k of a burst whose request was transferred at the clock edge at time c*period is ready no earlier than the first
// edge at or after c*period + tlat + k*tbeat, and the port moves at most one beat a cycle. A read beat and a write slot
// (the memory taking a beat of a write burst) are timed alike. All times are integers in ps; nothing is rounded.
//
//   mt_due(since, k, period, tlat, tbeat)       1 iff beat k is due at the edge `since` edges after its request's:
//                                               since * period >= tlat + k * tbeat
//   mt_ready(prod, total, delay, since, ...)    the beats of a burst of `total` that are ready by that edge, `prod`
//                                               of them ready before it: one more when beat `prod` is due there and
//                                               the environment does not delay it (`delay`); at most one an edge
//   mt_mix(x)                                   a 64-bit mixing step (splitmix64's): arbitrary contents that a seed
//                                               reproduces (gemm2's, not used by gemm)
function automatic bit mt_due(input longint since, input longint k, input longint period, input longint tlat,
                              input longint tbeat);
  return since * period >= tlat + k * tbeat;
endfunction

function automatic longint mt_ready(input longint prod, input longint total, input bit delay, input longint since,
                                    input longint period, input longint tlat, input longint tbeat);
  return (prod < total && !delay && mt_due(since, prod, period, tlat, tbeat)) ? prod + 1 : prod;
endfunction

function automatic logic [63:0] mt_mix(input logic [63:0] x);
  logic [63:0] z;
  z = x + 64'h9E37_79B9_7F4A_7C15;
  z = (z ^ (z >> 30)) * 64'hBF58_476D_1CE4_E5B9;
  z = (z ^ (z >> 27)) * 64'h94D0_49BB_1331_11EB;
  return z ^ (z >> 31);
endfunction

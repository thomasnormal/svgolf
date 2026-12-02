// gemm_pkg: the types of the ports of task `gemm` (README.md, "The interface"; decided 2026-12-02).
//
// The task provides this file and the check reads it before an entry's design: an entry uses the types as they are
// and does not declare a package of this name. A packed struct's FIRST field is its MOST significant bits, so the
// order of the fields below is the bit layout the environment drives and reads. A design may use the types inside
// its own modules too.
package gemm_pkg;

  // A job: the layer's size, its batch and its output stage (90 bits).
  typedef struct packed {
    logic [3:0]  lgn;      // log2 N
    logic [15:0] batch;    // the number of vectors
    logic [15:0] mul;      // M
    logic [5:0]  shift;    // s
    logic [15:0] zp;       // the zero point
    logic [15:0] lo;       // the clamp's least result
    logic [15:0] hi;       // the clamp's largest result
  } job_t;

  // A burst request to the weights' memory: `len` beats from beat `addr` of the job's image (56 bits).
  typedef struct packed {
    logic [31:0] addr;
    logic [23:0] len;
  } burst_t;

  // A segment of the activation store or of the result store: segment `seg` of vector `vec`, its entries
  // seg*E .. seg*E + E - 1 (21 bits).
  typedef struct packed {
    logic [15:0] vec;
    logic [4:0]  seg;
  } seg_t;

endpackage

// gemm2_pkg: the types of the ports of task `gemm2` (README.md, "The interface"), grouped as gemm's are (packed
// structs, decided 2026-12-02 for gemm).
//
// The task provides this file and the check reads it before an entry's design: an entry uses the types as they are
// and does not declare a package of this name. A packed struct's FIRST field is its MOST significant bits, so the
// order of the fields below is the bit layout the environment drives and reads. A design may use the types inside
// its own modules too.
package gemm2_pkg;

  // A job: the layer's size, its batch and its output stage (90 bits; gemm's job_t, field for field).
  typedef struct packed {
    logic [3:0]  lgn;      // log2 N
    logic [15:0] batch;    // the number of vectors
    logic [15:0] mul;      // M
    logic [5:0]  shift;    // s
    logic [15:0] zp;       // the zero point
    logic [15:0] lo;       // the clamp's least result
    logic [15:0] hi;       // the clamp's largest result
  } job_t;

  // A request to the memory: `count` whole rows from row `row` of region `region`, read or written (67 bits). The
  // regions: 0 the weights (read only), 1 the activations (read only), 2 the results (read and write); 3 is refused.
  typedef struct packed {
    logic        write;    // 1: a write burst (the results region only); 0: a read burst
    logic [1:0]  region;
    logic [31:0] row;      // the first row, inside the region
    logic [31:0] count;    // rows, at least 1: the burst is count * 2^LGR beats
  } rq_t;

endpackage

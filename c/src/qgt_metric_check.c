/* Adapter for the pinned QGTL pure-state metric; one normalized state and tangent per row. */
#include <stdio.h>
#include "quantum_geometric/distributed/differential_geometry.h"

int main(void) {
    diffgeo_engine_t *engine = diffgeo_engine_create();
    if (!engine) return 1;
    ComplexDouble state[16], tangent[16];
    unsigned dim;
    int status;
    while ((status = scanf("%u", &dim)) == 1) {
        if (dim != 4 && dim != 16) return 2;
        for (unsigned i = 0; i < dim; ++i) {
            if (scanf("%lf %lf %lf %lf", &state[i].real, &state[i].imag,
                      &tangent[i].real, &tangent[i].imag) != 4) return 3;
        }
        double metric;
        if (!diffgeo_compute_fubini_study(engine, state, dim, tangent, 1, &metric)) return 4;
        printf("%.17g\n", metric);
    }
    diffgeo_engine_destroy(engine);
    return status == EOF ? 0 : 5;
}

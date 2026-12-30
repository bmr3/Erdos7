# Marcas espaciales para un cofactor cualquiera

Marks14, Load14 y Power14 se compilan en este orden después de Pool14. El vector del cofactor contiene las profundidades de los siete ejes desde 7 hasta 29. Para el mismo vector y el mismo par de profundidades iniciales, la inyectividad impone a lo sumo una etiqueta. Se elige una celda activa que toque la etiqueta si existe tal contacto. Las demás celdas tocadas por esa etiqueta coinciden en cada coordenada que determine el prefijo. Cuando no hay contacto se usa una celda activa arbitraria.

Para cada cofactor n se codifican las posiciones de 3n, 9n, 5n y 15n en el entero $140b+28r+7c+t$ entre 0 y 279. Para cada celda z, la función score cuenta cuántas de las cuatro posiciones coinciden con sus coordenadas. La misma celda elegida para 45n se conserva en todos los puntos del plano.

El teorema CofactorMarks.load_bound acota el número de incidencias con profundidades $i≤2$ y $j≤1$ por uno más el score de la celda y el indicador de la posición de 45n. El primer sumando cubre la etiqueta n. El teorema power_marks elige simultáneamente los códigos de las potencias de 7. Para los parámetros de descuento se usan los scores de 7 y de 49. Con esos parámetros se acota completed7 en cada exponente por los términos anteriores más las incidencias residuales.

La parte residual cuenta los prefijos con $i>2$ o $j>1$. [Bound14.lean](../Lean/Bound14.lean) y [Prices14.lean](../Lean/Prices14.lean) acotan su coste mediante capas anidadas. [NestedBill14.lean](../Lean/NestedBill14.lean) da la estimación simultánea de todas las etapas. Las maximizaciones que producen los numeradores de la tabla externa siguen pendientes.

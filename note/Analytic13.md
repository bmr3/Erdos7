# Costes por cofactor para todas las alturas

Los resultados se encuentran en el espacio de nombres `OddCoverAnalytic`. El orden de compilación es Stage13, Cofactor13, Offset13, Moment13, Base13 y Normalize13. La prueba comienza en las estructuras `Axis` y `Mix` del proyecto.

## Incidencias y umbrales

Para una historia de profundidades aceptadas se mantienen M etiquetas, una por vector de exponentes de los primos anteriores. Si el siguiente nivel es j, la etiqueta b de una clase aceptada se transforma en b(j+1)+e, donde e es la profundidad en la coordenada actual. Se mantiene el rango de 0 a M(j+1)−1 y la etiqueta cero corresponde al cofactor puro.

El lema `charge_identity` descompone el presupuesto de la etapa en las cuentas efectivas por exponente y etiqueta. La cuenta se completa al menos a uno por etiqueta. Para M inferior al umbral K, el cofactor puro recibe la bisagra de umbral ⌊K/M⌋ y los demás la mezcla de dos bisagras con peso (K mod M)/(M−1) cuando M > 1. Para M ≥ K, se utiliza la constante M−K y una bisagra de umbral uno por etiqueta.

La inducción de `charge_le_separate` aplica este cálculo a las coordenadas restantes. `explicit7_le_separate7` conserva el descuento espacial ya probado en 7 y demuestra la desigualdad para el perfil concreto de los seis primos siguientes. `bill_le_separated` es puntual para cualquier par de tablas de profundidades y residuos y no necesita la existencia de una cobertura.

## Eliminación de la altura en el término constante

El lema `separate7_le_base` acota la constante por la ley ordinaria. Acumular el exceso de los estados siguientes produce una función creciente f(M) que es afín a partir de M = 16. La primera diferencia de f(M(j+1)) es entonces constante para j ≥ 16. El operador de `expect16` retiene los átomos desde 0 hasta 15, utiliza en 16 toda la masa restante y agrega la corrección exacta

$$\frac{c}{p^{16}(p-1)}\big(f(18M)-f(17M)\big).$$

La suma por partes de `full_dominates` demuestra que esta operación domina cada truncamiento finito, incluidas las alturas menores que 16. Por inducción, `base7_le_universal` acota la constante original por `universal k`, una expresión finita sin parámetros de altura. Esto sigue permitiendo todos los exponentes en los términos variables.

El control adicional `python3 verify_offset.py ruta/a/tables.log` evalúa esa expresión con fracciones y compara los tres resultados con el registro de la programación dinámica de precios. Es un control externo de concordancia.

## Alcance

En la normalización se usa el valor completo de `universal k`. El mayorante lineal auxiliar, que sustituye el exceso por M−1 para probar que `universal k` es menor que 1, no sustituye a esa constante al calcular precios.

La parte variable en `marginalBill` sigue siendo una suma sobre etiquetas, estados y exponentes, con dependencia de la geometría real. Queda por comprobar en Lean su agrupación en los 41 perfiles de precios y la estimación espacial que produce los enteros exportados.
